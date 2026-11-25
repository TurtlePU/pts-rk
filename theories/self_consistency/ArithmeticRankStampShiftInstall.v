(** Rebuild a shifted occurrence in the target least relation, preserving
    its stamp, grade, head flag and every numerical rank constraint. *)
From Stdlib Require Import Lists.List Lia.
From PTSrk.SelfConsistency Require Import ElementaryArithmeticSyntax ElementaryArithmetic ArithmeticEquality ArithmeticLogicalDeductions ArithmeticOrderDeductions ArithmeticDiscreteOrder ArithmeticSuccessorDeductions ArithmeticFormulaActions ArithmeticCheckerProgram ArithmeticCheckerFacts ArithmeticTreeCodes ArithmeticCallSyntax ArithmeticCallBounds ArithmeticStructuralCallBounds ArithmeticFactTransport ArithmeticRankedRedexProgram ArithmeticRankedRedexCases ArithmeticRankStampConstructors ArithmeticRankStampShiftSyntax ArithmeticSuperdevelopmentSubstitutionInduction.
Module ArithmeticRankStampShiftInstall.
Import ListNotations ElementaryArithmeticSyntax.ElementaryArithmeticSyntax ElementaryArithmetic.ElementaryArithmetic ArithmeticEquality.ArithmeticEquality ArithmeticLogicalDeductions.ArithmeticLogicalDeductions ArithmeticOrderDeductions.ArithmeticOrderDeductions ArithmeticDiscreteOrder.ArithmeticDiscreteOrder ArithmeticCheckerProgram.ArithmeticCheckerProgram ArithmeticSuperdevelopmentSubstitutionInduction.ArithmeticSuperdevelopmentSubstitutionInduction ArithmeticRankedRedexProgram.ArithmeticRankedRedexProgram ArithmeticRankedRedexCases.ArithmeticRankedRedexCases ArithmeticRankStampShiftSyntax.ArithmeticRankStampShiftSyntax.
Local Abbreviation fs:=(nat->term).
Definition lift G p K f (m:forall H,derives G H->derives K (rename_formula f H)) (F:setup G p):setup K (ren f p).
Proof.
 destruct F as [[[a b] c] e];repeat split.
 - pose proof (m _ a) as h;unfold model_at in h|-*;rewrite ArithmeticRankedRedexProgram.model_rename in h;exact h.
 - pose proof (m _ b) as h;unfold model_at in h|-*;rewrite ArithmeticRankedRedexProgram.model_rename in h;exact h.
 - pose proof (m _ c) as h;rewrite ArithmeticCheckerFacts.model_rename in h;exact h.
 - pose proof (m _ e) as h;unfold capacity,query in h;cbn [rename_formula] in h;rewrite ArithmeticCallSyntax.invoke_rename in h;exact h.
Defined.
Definition head G p d n t l g h (F:setup G p)
 (D:derives G (Le d (width p))) (N:derives G (Le n (width p))) (T:derives G (Le t (width p)))
 (L:derives G (Le l (width p))) (A:derives G (Le g (width p))) (H:derives G (Le h (width p))):
 derives G (Le (query d n t l g h) (p 4)).
Proof.
 eapply transitive;[|exact (snd F)];unfold query,capacity,ArithmeticRankedRedexProgram.query,invoke;cbn [tuple_term].
 repeat apply ArithmeticStructuralCallBounds.pair_monotone;first [assumption|apply reflexive].
Defined.
Definition width_room G p (F:setup G p):derives G (Le (width p) (p 4)).
Proof. eapply transitive;[exact (ArithmeticCallBounds.call_field G Context (repeat (width p) 6) 0)|exact (snd F)]. Defined.
Definition put_at k (s:fs) depth x y j:=match j with 1=>depth|2=>x|3=>match k with Leaf _=>s 3|_=>y end|_=>s j end.
Definition install_at G p k s depth x y u (F:setup G p)
 (B:forall i,i<arity k->derives G (Le (s i) (p 0)))
 (nn:derives G (Le depth (width p))) (X:derives G (Le x (width p))) (Y:derives G (Le y (width p)))
 (T:derives G (Le u (width p))) (E:derives G (Eq (source k (put_at k s depth x y)) u))
 (O:derives G (entry (side p false) (s 0) (s 1) (source k s) (stamp k s) (grade k s) (flag k)))
 (C:derives G (constraints k s)) (V:data G k (side p true) (put_at k s depth x y)):
 derives G (entry (side p true) (s 0) depth u (stamp k s) (grade k s) (flag k)).
Proof.
 pose proof (and_left _ _ _ (budgets G p)) as c.
 assert (old:derives G (Le (p 0) (width p))) by (apply ArithmeticCallBounds.forget_successor;exact c).
 assert (field:forall j,derives G (Le (nth j [s 0;s 1;source k s;stamp k s;grade k s;flag k] Zero) (width p))).
 { intros j;eapply transitive;[apply reflects;exact (ArithmeticCheckerFacts.field_bound _ (p 1) (Succ(p 0)) Context [s 0;s 1;source k s;stamp k s;grade k s;flag k] j O)|exact old]. }
 assert (local:forall j,j<arity k->derives G (Le (put_at k s depth x y j) (p 4))).
 { intros j e;eapply transitive;[|exact (width_room G p F)];destruct j as [|[|[|[|j]]]];cbn [put_at].
   - eapply transitive;[apply B;exact e|exact old].
   - exact nn.
   - exact X.
   - destruct k;try exact Y;eapply transitive;[apply B;exact e|exact old].
   - eapply transitive;[apply B;exact e|exact old]. }
 assert (ht:derives G (Le (source k (put_at k s depth x y)) (width p))) by (eapply left_equality;[apply symmetry;exact E|exact T]).
 pose proof (head G p (s 0) depth _ _ _ _ F (field 0) nn ht (field 3) (field 4) (field 5)) as cap.
 destruct k as [v|v|v];destruct v.
 all: eapply ArithmeticFactTransport.transport;[|eapply ArithmeticRankStampConstructors.install;[exact (snd (fst (fst F)))|exact local|exact cap|exact C|exact V]];
 split;[apply eq_reflexivity|split;[apply eq_reflexivity|split;[exact E|repeat split;first [apply eq_reflexivity|exact tt]]]].
Defined.
Definition put k (s:fs) x y j:=match j with 1=>Succ (s 1)|2=>x|3=>match k with Leaf _=>s 3|_=>y end|_=>s j end.
Definition install G p k s x y u (F:setup G p)
 (B:forall i,i<arity k->derives G (Le (s i) (p 0)))
 (X:derives G (Le x (width p))) (Y:derives G (Le y (width p)))
 (T:derives G (Le u (width p))) (E:derives G (Eq (source k (put k s x y)) u))
 (O:derives G (entry (side p false) (s 0) (s 1) (source k s) (stamp k s) (grade k s) (flag k)))
 (C:derives G (constraints k s)) (V:data G k (side p true) (put k s x y)):
 derives G (entry (side p true) (s 0) (Succ (s 1)) u (stamp k s) (grade k s) (flag k)).
Proof.
 eapply (install_at G p k s (Succ(s 1)) x y u F B);[|exact X|exact Y|exact T|exact E|exact O|exact C|exact V].
 eapply transitive;[apply ArithmeticSuccessorDeductions.successor_monotone;apply reflects;exact (ArithmeticCheckerFacts.field_bound _ (p 1) (Succ (p 0)) Context [s 0;s 1;source k s;stamp k s;grade k s;flag k] 1 O)|eapply and_left;exact (budgets G p)].
Defined.
End ArithmeticRankStampShiftInstall.
Print Assumptions ArithmeticRankStampShiftInstall.install.
