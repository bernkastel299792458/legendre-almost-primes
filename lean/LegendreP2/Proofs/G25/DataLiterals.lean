import LegendreP2.Proofs.G25.DataCodec

/-! S9 §5. The literal elaborator builds an ordinary kernel term consisting
only of a list, pairs and natural numerals. All mathematical tests take
place on that term. -/
namespace LegendreP2.Proofs.G25

open Lean Elab Term in
elab "frozenPairs%" s:str : term => do
  let nat := Lean.mkConst ``Nat
  let pair := mkApp2 (Lean.mkConst ``Prod [.zero, .zero]) nat nat
  let make := mkApp2 (Lean.mkConst ``Prod.mk [.zero, .zero]) nat nat
  let mut items := #[]
  for line in s.getString.splitOn "\n" do
    if !line.isEmpty then
      let [a, b] := line.splitOn " " | throwError "expected two natural numbers"
      let some x := a.toNat? | throwError "invalid first digit group"
      let some y := b.toNat? | throwError "invalid second digit group"
      items := items.push (mkApp2 make (mkNatLit x) (mkNatLit y))
  Meta.mkListLit pair items.toList

def decodeRadius (n : ℕ) : ℚ := ((n / 10^50 : ℕ) : ℚ) / (n % 10^50 : ℕ)

def decodeRadii (p : ℕ × ℕ) : ℚ × ℚ := (decodeRadius p.1, decodeRadius p.2)

end LegendreP2.Proofs.G25
