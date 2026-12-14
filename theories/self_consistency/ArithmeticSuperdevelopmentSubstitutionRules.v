(** A constructor induction for the actual finite graph. Recursive hypotheses
    are supplied only for the two strict children of a witnessed source. *)
From Stdlib Require Import Lists.List.
From PTSrk.SelfConsistency Require Import ElementaryArithmeticSyntax ElementaryArithmetic ArithmeticEquality ArithmeticLogicalDeductions ArithmeticOrderDeductions ArithmeticDomainSyntax ArithmeticFormulaActions ArithmeticCheckerProgram ArithmeticFactTransport ArithmeticWorkerBodyParallelProgram ArithmeticBinaryConstructors ArithmeticFusedZeroFrameWitnesses ArithmeticSuperdevelopment ArithmeticSuperdevelopmentSubstitutionInduction ArithmeticSuperdevelopmentSubstitutionCases.
Module ArithmeticSuperdevelopmentSubstitutionRules.
Import ListNotations ElementaryArithmeticSyntax.ElementaryArithmeticSyntax ElementaryArithmetic.ElementaryArithmetic ArithmeticEquality.ArithmeticEquality ArithmeticLogicalDeductions.ArithmeticLogicalDeductions ArithmeticOrderDeductions.ArithmeticOrderDeductions
 ArithmeticFormulaActions.ArithmeticFormulaActions ArithmeticCheckerProgram.ArithmeticCheckerProgram ArithmeticBinaryConstructors.ArithmeticBinaryConstructors
 ArithmeticSuperdevelopmentSubstitutionInduction.ArithmeticSuperdevelopmentSubstitutionInduction ArithmeticSuperdevelopmentSubstitutionCases.ArithmeticSuperdevelopmentSubstitutionCases.
Local Abbreviation move:=ArithmeticFusedZeroFrameWitnesses.move.
Definition mapped G A k p (s:nat->term):Type:=match k with Id=>unit|_=>
 (derives G (test A p (s 0) (s 1) (left k s)) * derives G (test A p (next (node k) (s 0)) (s 2) (right k s)))%type end.
Definition algebra G A p:=forall K f,move G K f->forall q,(forall i,q i=rename_term f (p i))->forall k s,
 (forall i,i<arity k->derives K (Le (s i) (q 0)))->derives K (observed q (s 0) (input k s) (output k s))->raw K k q s->mapped K A k q s->derives K (test A q (s 0) (input k s) (output k s)).
Definition compose G K J f g (a:move G K f) (b:move K J g):move G J (fun i=>g (f i)).
Proof. intros Z z;pose proof (b _ (a _ z)) as zz;rewrite ArithmeticDomainSyntax.rename_formula_comp in zz;exact zz. Defined.
Lemma test_inst A p u n t v: test A (sub (replace_zero u) (ren S p)) n t v=test A p n t v.
Proof. apply test_ext;intro i;apply instantiate_shift_term. Qed.
Definition equal G A p n n' t t' u u' (N:derives G (Eq n n')) (T:derives G (Eq t t')) (U:derives G (Eq u u'))
 (H:derives G (test A p n t u)):derives G (test A p n' t' u').
Proof.
 pose proof (eq_subst G n n' (test A (ren S p) (Var 0) (shift_term t) (shift_term u))) as nn;unfold inst in nn;rewrite !test_subst,!test_inst,!instantiate_shift_term in nn.
 pose proof (eq_subst G t t' (test A (ren S p) (shift_term n') (Var 0) (shift_term u))) as tt;unfold inst in tt;rewrite !test_subst,!test_inst,!instantiate_shift_term in tt.
 pose proof (eq_subst G u u' (test A (ren S p) (shift_term n') (shift_term t') (Var 0))) as uu;unfold inst in uu;rewrite !test_subst,!test_inst,!instantiate_shift_term in uu.
 exact (uu U (tt T (nn N H))).
Defined.
Definition children G A p k t s (I:derives G (prior A p t)) (E:derives G (Eq (input k s) t)) (D:raw G k p s):mapped G A k p s.
Proof.
 destruct k;[exact tt| | | |];destruct D as [l [r extra]];split.
 all: eapply child;[exact I|eapply right_equality;[exact E|first [apply first_bound|apply second_bound]]|first [exact l|exact r]].
Defined.
Lemma checked_ext p q (E:forall i,p i=q i):checked p=checked q.
Proof. unfold checked;rewrite (E 0),(E 1),(E 2),(E 3);reflexivity. Qed.
Definition one G A p (M:derives G (checked p)) (F:algebra G A p):step G A p.
Proof.
 intros K f m q eqp n t u I O.
 pose proof (m _ M) as mm;rewrite checked_rename, <-(checked_ext q (ren f p) eqp) in mm.
 eapply (invert K q n t u);[exact mm|exact O|];intros J g h k s bound en et eu d;rewrite test_rename.
 pose proof (h _ I) as ii;rewrite prior_rename in ii.
 eapply equal;[exact en|exact et|exact eu|].
 eapply (F J (fun i=>g (f i)) (compose G K J f g m h) (ren g q)).
 - intros i;unfold ren;rewrite eqp,rename_term_comp;reflexivity.
 - exact bound.
 - pose proof (h _ O) as o;unfold observed in o;rewrite ArithmeticWorkerBodyParallelProgram.pass_rename in o.
   eapply ArithmeticFactTransport.transport;[|exact o];split;[apply symmetry;exact en|split;[apply symmetry;exact et|split;[apply symmetry;exact eu|exact tt]]].
 - exact d.
 - exact (children J A (ren g q) k (rename_term g t) s ii et d).
Defined.
Theorem induction G A p (M:derives G (checked p)) (F:algebra G A p) n t u (O:derives G (observed p n t u)):derives G (test A p n t u).
Proof. exact (run G A p (one G A p M F) n t u O). Qed.
End ArithmeticSuperdevelopmentSubstitutionRules.
Print Assumptions ArithmeticSuperdevelopmentSubstitutionRules.induction.
