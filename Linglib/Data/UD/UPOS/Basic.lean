module

/-! Lightweight label declarations; mathematical instances and theorems are
provided by the original full module. -/

@[expose] public section

namespace UD

/-- The universal part-of-speech tags of Universal Dependencies, one of which every word of every
language can be assigned. -/
inductive UPOS where
  /-- A common noun. -/
  | NOUN
  /-- A proper noun. -/
  | PROPN
  /-- A main verb. -/
  | VERB
  /-- An auxiliary verb or other tense, aspect or mood particle. -/
  | AUX
  /-- An adjective. -/
  | ADJ
  /-- A determiner, articles included. -/
  | DET
  /-- A cardinal numeral. -/
  | NUM
  /-- An adverb. -/
  | ADV
  /-- A pronoun. -/
  | PRON
  /-- An adposition, a preposition or a postposition. -/
  | ADP
  /-- A coordinating conjunction. -/
  | CCONJ
  /-- A subordinating conjunction. -/
  | SCONJ
  /-- An interjection. -/
  | INTJ
  /-- A particle, a special single-word marker of some languages. -/
  | PART
  /-- A word of no other category, such as a word of a foreign-language expression. -/
  | X
  /-- A symbol other than punctuation, such as a hash sign or an emoji. -/
  | SYM
  /-- Punctuation. -/
  | PUNCT
  deriving DecidableEq, Inhabited, Repr

namespace UPOS

/-- The eight traditional parts of speech of English. -/
inductive TraditionalPOS where
  | noun
  | verb
  | adjective
  | adverb
  | pronoun
  | preposition
  | conjunction
  | interjection
  deriving DecidableEq, Repr

/-- The traditional part of speech a tag refines, if any. -/
def traditional : UPOS → Option TraditionalPOS
  | NOUN | PROPN => some .noun
  | VERB | AUX => some .verb
  | ADJ | DET | NUM => some .adjective
  | ADV => some .adverb
  | PRON => some .pronoun
  | ADP => some .preposition
  | CCONJ | SCONJ => some .conjunction
  | INTJ => some .interjection
  | PART | X | SYM | PUNCT => none
end UPOS

end UD
