"""Candidate-only official stock Lake A/B qualification. No archive/cache imports."""
import hashlib,json,os,subprocess as sp,sys,time
from pathlib import Path as P
H=P(__file__).resolve().parent;R=H.parent.parent
m=json.loads((H/'manifest.json').read_text());sha=lambda b:hashlib.sha256(b).hexdigest();fh=lambda p:sha(p.read_bytes())
mode=sys.argv[1];assert mode in ('runtime','legacy')
assert os.environ['GITHUB_REF']=='refs/heads/dot/tree-runtime-qualification-3f591'
assert os.environ['GITHUB_REPOSITORY']=='lean-cn-law/linglib'
def git(*a,cwd=R):return sp.check_output(['git',*a],cwd=cwd).decode().strip()
assert git('rev-parse','HEAD')==os.environ['GITHUB_SHA']
assert mode=='legacy'
assert git('rev-list','--parents','-n','1','HEAD').split()==[os.environ['GITHUB_SHA'],m['runtime_qualified_commit']]
assert git('rev-list','--parents','-n','1',m['runtime_qualified_commit']).split()==[m['runtime_qualified_commit'],m['previous']]
# Prior successful runtime is exactly this source and fixture: no changed runtime path.
assert set(git('diff','--name-only',m['runtime_qualified_commit'],'HEAD').splitlines())=={'qualification/tree-runtime/OriginalAPI.lean','qualification/tree-runtime/manifest.json','qualification/tree-runtime/verify.py','.github/workflows/tree-runtime-qualification.yml'}
assert git('rev-list','--parents','-n','1',m['previous']).split()==[m['previous'],m['parent']]
def check_source():
 for q,h in (m['config']|m['source']|m['fixture_sha']).items():assert fh(R/q)==h,q
check_source();assert not (R/'.lake').exists(),'cold build must begin without .lake'
lock=json.loads((R/'lake-manifest.json').read_text())
assert git('diff','--name-only',m['parent'],'HEAD').splitlines() and set(git('diff','--name-only',m['parent'],'HEAD').splitlines())==set(m['source'])|{str(x.relative_to(R)) for x in H.iterdir() if x.is_file()}|{'.github/workflows/tree-runtime-qualification.yml'}
def run(label,args,stdin=None):
 t=time.monotonic();print('BEGIN',mode,label,args,flush=True)
 p=sp.run(['/usr/bin/time','-v',*args],cwd=R,input=stdin,check=False)
 seconds=time.monotonic()-t;print('TIMING',json.dumps({'mode':mode,'phase':label,'seconds':seconds,'rc':p.returncode}),flush=True)
 p.check_returncode()
run('pinned-toolchain',['lean','--version'])
roots=m[mode];targets=['+'+x+':olean' for x in roots]
run('cold-stock-build',['lake','--no-cache','build',*targets])
for x in lock['packages']:
 p=R/'.lake/packages'/x['name'].strip('«»')
 assert git('rev-parse','HEAD',cwd=p)==x['rev'],p
 assert not git('status','--porcelain','--untracked-files=no',cwd=p),p
for q in m[mode+'_setup']:
 setup=R/'.lake/build/ir'/P(q).with_suffix('.setup.json')
 s=json.loads(setup.read_text());assert s['isModule'] and all(s['options'].get(k) is v for k,v in m['options'].items()),(q,s.get('options'))
 print('OFFICIAL SETUP',q,fh(setup),s['options'],flush=True)
run('stock-no-build',['lake','--no-build','--no-cache','build',*targets])
run('actual-compatibility-fixture',['lake','env','lean','-j1','--stdin'],(H/('Runtime.lean' if mode=='runtime' else 'OriginalAPI.lean')).read_bytes())
run('actual-transitive-imports',['lake','--no-build','-q','query','--json',*['+'+x+':transImports' for x in roots]])
check_source();print('PASS OFFICIAL STOCK QUALIFICATION',mode,os.environ['GITHUB_SHA'],flush=True)
