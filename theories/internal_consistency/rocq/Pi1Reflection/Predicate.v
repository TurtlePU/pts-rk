(** Boolean characteristic function of a fixed bounded matrix in standard
    arithmetic. The bound term has no occurrence of the newly bound variable. *)
From Stdlib Require Import Arith.PeanoNat NArith.NArith Lists.List Bool.Bool Lia.
From Hw Require Import Theories Syntax EAInterpretation ArithmeticSemantics HFiniteMarginSemantics.
From CutTransfer Require Ground Transfer.
Unset Implicit Arguments.

Fixpoint characteristic (p:formula)(v:valuation) : bool :=
 match p with
 | Eq a b => N.eqb(term_denote v a)(term_denote v b)
 | Rel1 _ a => N.eqb(term_denote v a) 0
 | Rel2 r a b => let x:=term_denote v a in let y:=term_denote v b in
   match r with O=>N.leb x y | S O=>N.eqb(N.succ x)y | _=>N.eqb(N.pow 2 x)y end
 | Rel3 r a b c => let x:=term_denote v a in let y:=term_denote v b in
   N.eqb(match r with O=>N.add x y | _=>N.mul x y end)(term_denote v c)
 | Imp a b => negb(characteristic a v)||characteristic b v
 | Not a => negb(characteristic a v)
 | All (Imp (Rel2 O (Var O) t) q) =>
   forallb(fun i=>characteristic q (extend_valuation (N.of_nat i) v))
     (seq 0 (S(N.to_nat(term_denote(extend_valuation 0 v)t))))
 | All _ => false
 end.

Lemma independent t (unused:occurs_term 0 t=false) v x y :
 term_denote(extend_valuation x v)t=term_denote(extend_valuation y v)t.
Proof.
 induction t as [[|i]|f|f a ih|f a ih b jh];cbn in *;try reflexivity;try discriminate.
 - rewrite ih by assumption;reflexivity.
 - apply orb_false_iff in unused as [l r]. rewrite ih,jh by assumption;reflexivity.
Qed.

Theorem correct p (within:bounded p): forall v,
 characteristic p v=true <-> predicate_arithmetic_denote v p.
Proof.
 induction within as [a b|r a|r a b|r a b c|p bound ih|p q bp ih bq jh|t p unused bp ih];intro v.
 - apply N.eqb_eq.
 - apply N.eqb_eq.
 - destruct r as [|[|r]];[apply N.leb_le|apply N.eqb_eq|apply N.eqb_eq].
 - destruct r;apply N.eqb_eq.
 - cbn [characteristic predicate_arithmetic_denote];rewrite <-(ih v);destruct(characteristic p v);cbn;intuition discriminate.
 - cbn [characteristic predicate_arithmetic_denote];rewrite <-(ih v),<-(jh v);
   destruct(characteristic p v),(characteristic q v);cbn;intuition discriminate.
 - cbn [characteristic predicate_arithmetic_denote term_denote extend_valuation].
   rewrite forallb_forall;split.
   + intros all x le. rewrite (independent t unused v x 0%N) in le.
     specialize(all (N.to_nat x) ltac:(apply in_seq;lia));rewrite N2Nat.id in all;now apply ih.
   + intros all i mem;apply in_seq in mem;apply ih,all.
     rewrite (independent t unused v _ 0%N);lia.
Qed.

Corollary ground_refuter (classic:HSetSemantics.h_classical) m b xs q
 (bounds:bounded q)(legal:formula_wf TPred q=true)(scope:scoped(length xs)q=true)
 (reject:characteristic q (Ground.assignment xs)=false):
 Transfer.closed_at(Interpretation_of_R.functional.DirectRFirstOrder.FirstOrder.sentence_translation
  (Interpretation_of_R.functional.DirectRFunctionalSyntax.FunctionalSyntax.neg
   (FiniteReflection.Reading.close (CutTransfer.Prefix.stage b)
    (FullNATInterpretation.full_nat_translation m (Ground.sentence xs q))))).
Proof.
 apply (@Ground.refuter classic m b xs q bounds legal scope).
 intro truth;apply (correct q bounds) in truth;congruence.
Qed.
Print Assumptions correct.
Print Assumptions ground_refuter.
