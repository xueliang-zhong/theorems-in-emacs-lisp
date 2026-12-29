/-
Copyright (c) 2026 Xueliang Zhong.
Released under Apache 2.0 license as described in the file LICENSE.
-/

/-!
Elisp's string functions where Lean has none of the same meaning.

`string-trim` takes off spaces, tabs, newlines and carriage returns, which is
fewer than Lean's `Char.isWhitespace`; `split-string` with no separators
splits at those and at form feeds and vertical tabs.
-/

namespace Tel.Str

/-- What `string-trim` takes off: `[ \t\n\r]`. -/
def trimChar (c : Char) : Bool := c == ' ' || c == '\t' || c == '\n' || c == '\r'

def trimLeft (s : String) : String := String.ofList (s.toList.dropWhile trimChar)

def trimRight (s : String) : String :=
  String.ofList (s.toList.reverse.dropWhile trimChar).reverse

def trim (s : String) : String := trimLeft (trimRight s)

theorem dropWhile_length {α : Type} (p : α → Bool) : ∀ l : List α, (l.dropWhile p).length ≤ l.length
  | [] => by simp
  | a :: l => by
    have := dropWhile_length p l
    simp only [List.dropWhile]
    split <;> simp <;> omega

theorem trimLeft_length (s : String) : (trimLeft s).length ≤ s.length := by
  have := dropWhile_length trimChar s.toList
  simpa [trimLeft, ← String.length_toList] using this
grind_pattern trimLeft_length => trimLeft s

theorem trimRight_length (s : String) : (trimRight s).length ≤ s.length := by
  have := dropWhile_length trimChar s.toList.reverse
  simpa [trimRight, ← String.length_toList] using this
grind_pattern trimRight_length => trimRight s

theorem trim_length (s : String) : (trim s).length ≤ s.length :=
  Nat.le_trans (trimLeft_length _) (trimRight_length s)
grind_pattern trim_length => trim s

/-- Where `split-string` splits by default: `[ \f\t\n\r\v]`. -/
def wordSep (c : Char) : Bool :=
  c == ' ' || c == '\x0c' || c == '\t' || c == '\n' || c == '\r' || c == '\x0b'

/-- The parts of `cs` between the characters where `p` holds. -/
def splitWhen (p : Char → Bool) : List Char → List (List Char)
  | [] => [[]]
  | c :: rest =>
    if p c then [] :: splitWhen p rest
    else match splitWhen p rest with
      | w :: ws => (c :: w) :: ws
      | [] => [[c]]

/-- `(split-string s)`: the words of `s`, without empty ones. -/
def words (s : String) : List String :=
  ((splitWhen wordSep s.toList).map String.ofList).filter (· ≠ "")

def searchFrom (needle : List Char) : List Char → Nat → Option Nat
  | hay, i =>
    if needle.isPrefixOf hay then some i
    else match hay with
      | [] => none
      | _ :: rest => searchFrom needle rest (i + 1)

/-- `(string-search needle hay)`: where `needle` first starts in `hay`. -/
def search (needle hay : String) : Option Nat := searchFrom needle.toList hay.toList 0

/-- What `string-prefix-p` says of lengths. -/
theorem isPrefixOf_length {l₁ l₂ : List Char} (h : l₁.isPrefixOf l₂ = true) :
    l₁.length ≤ l₂.length := (List.isPrefixOf_iff_prefix.mp h).length_le
grind_pattern isPrefixOf_length => l₁.isPrefixOf l₂

theorem isPrefixOf_string_length {p : List Char} {s : String} (h : p.isPrefixOf s.toList = true) :
    p.length ≤ s.length := by
  simpa [String.length_toList] using isPrefixOf_length h
grind_pattern isPrefixOf_string_length => p.isPrefixOf s.toList

/-- What `string-suffix-p` says of lengths. -/
theorem isSuffixOf_length {l₁ l₂ : List Char} (h : l₁.isSuffixOf l₂ = true) :
    l₁.length ≤ l₂.length := (List.isSuffixOf_iff_suffix.mp h).length_le
grind_pattern isSuffixOf_length => l₁.isSuffixOf l₂

theorem isSuffixOf_string_length {p : List Char} {s : String} (h : p.isSuffixOf s.toList = true) :
    p.length ≤ s.length := by
  simpa [String.length_toList] using isSuffixOf_length h
grind_pattern isSuffixOf_string_length => p.isSuffixOf s.toList

end Tel.Str
