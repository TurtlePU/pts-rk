(** The bounded successor assertion records both original and returned
    binder shapes, the raised ordinary operand, and the exact shared
    history length. All 18 witnesses live under one fixed root bound. *)
From Stdlib Require Import Lists.List Arith.PeanoNat Lia.
From PTSrk.SelfConsistency Require Import StructuralCodes ElementaryArithmeticSyntax ElementaryArithmetic ArithmeticEquality ArithmeticLogicalDeductions
 ArithmeticCheckerProgram ArithmeticCheckerFacts ArithmeticHereditaryNormalSetup ArithmeticFusedSymbolicSite ArithmeticFusedSymbolicSiteBounds
 ArithmeticParallelPassObservation ArithmeticBoundedQuantifierBlocks ArithmeticBoundedClauseSyntax ArithmeticQuantifierBlocks ArithmeticClauseFormula
 ArithmeticLocalAssignments ArithmeticWitnessAssignments ArithmeticContextInsertionSyntax ArithmeticBinaryConstructors.
Module ArithmeticFusedSymbolicSiteStep.
Import ListNotations StructuralCodes ElementaryArithmeticSyntax.ElementaryArithmeticSyntax ElementaryArithmetic.ElementaryArithmetic ArithmeticEquality.ArithmeticEquality
 ArithmeticLogicalDeductions.ArithmeticLogicalDeductions ArithmeticCheckerProgram.ArithmeticCheckerProgram ArithmeticCheckerFacts.ArithmeticCheckerFacts ArithmeticHereditaryNormalSetup.ArithmeticHereditaryNormalSetup
 ArithmeticClauseFormula.ArithmeticClauseFormula ArithmeticQuantifierBlocks.ArithmeticQuantifierBlocks.
Local Abbreviation rn:=rename_term. Local Abbreviation ren:=ArithmeticParallelPassObservation.ren. Local Abbreviation sub:=ArithmeticParallelPassObservation.sub.
Local Abbreviation lim:=ArithmeticFusedSymbolicSiteBounds.limit. Local Abbreviation state:=ArithmeticFusedSymbolicSite.state.
Local Abbreviation lam:=(binary TLam). Local Abbreviation pi:=(binary TPi). Local Abbreviation xt:=(binary GExtend).
Definition link Q (s v:nat->term) ann:=And (Eq (s 4)(lam ann (v 4)))(And (Eq (s 5)(pi ann (v 5)))
 (And (Eq (s 8)(lam (v 17)(v 8)))(And (Eq (s 11)(pi (v 17)(v 11)))
 (And (Eq (v 0)(Succ(s 0)))(And (Eq (v 1)(xt(s 1)ann))(And (Eq (v 2)(Succ(s 2)))
 (And (fact (syntax_table Q)(Succ(syntax_bound Q)) Shift [Zero;s 3;v 3])
 (And (Eq (v 12)(s 12))(And (Eq (Succ(v 15))(s 15))(And (Le (Succ(v 7))(s 7))(Le (Succ(v 10))(s 10)))))))))))).
Definition point Q p q s a v:=And (state Q p q v)(link Q s v a).
Definition step Q p q s a:=ArithmeticBoundedQuantifierBlocks.exists_block 18 (lim Q p q)
 (point (up_parameters 18 Q)(ren (fun i=>18+i)p)(ren (fun i=>18+i)q)(ren (fun i=>18+i)s)(up 18 a)Var).
Lemma point_ren Q p q s a v f:rename_formula f (point Q p q s a v)=point (rename_parameters f Q)(ren f p)(ren f q)(ren f s)(rn f a)(ren f v).
Proof. unfold point,link;cbn [rename_formula];rewrite ArithmeticFusedSymbolicSite.state_ren,!ArithmeticBinaryConstructors.binary_rename,fact_rename;reflexivity. Qed.
Lemma point_sub Q p q s a v f:subst_formula f (point Q p q s a v)=point (subst_parameters f Q)(sub f p)(sub f q)(sub f s)(subst_term f a)(sub f v).
Proof. unfold point,link;cbn [subst_formula];rewrite ArithmeticFusedSymbolicSite.state_sub,!ArithmeticContextInsertionSyntax.binary_subst,fact_subst;reflexivity. Qed.
Lemma step_ren Q p q s a f:rename_formula f (step Q p q s a)=step (rename_parameters f Q)(ren f p)(ren f q)(ren f s)(rn f a).
Proof. unfold step;rewrite ArithmeticBoundedClauseSyntax.block_rename,point_ren,ArithmeticFusedSymbolicSiteBounds.limit_ren,up_parameters_rename,ArithmeticBoundedClauseSyntax.up_rename.
 unfold point,state,ArithmeticFusedSymbolicSite.receipt,link,ren.
 change (rename_term (fun i=>18+i) ?t) with (up 18 t);repeat rewrite ArithmeticBoundedClauseSyntax.up_rename;reflexivity. Qed.
Lemma bounded_step Q p q s a:bounded (step Q p q s a).
Proof. unfold step;apply ArithmeticBoundedQuantifierBlocks.exists_bounded;unfold point,link;
 repeat first [apply ArithmeticFusedSymbolicSite.state_bounded|apply fact_bounded|apply bounded_and|constructor]. Qed.
Definition witness G Q p q s a v (at0:derives G (point Q p q s a v))(last:derives G (Le (v 17)(lim Q p q))):derives G (step Q p q s a).
Proof.
 unfold step;eapply (ArithmeticWitnessAssignments.witnesses G 18 _ _ v).
 - intros i bound;destruct (Nat.eq_dec i 17) as [->|ne];[exact last|eapply ArithmeticFusedSymbolicSiteBounds.field;[exact (and_left _ _ _ at0)|lia]].
 - rewrite point_sub,parameters_assign,ArithmeticLocalAssignments.assign_up;unfold point,state,ArithmeticFusedSymbolicSite.receipt,link,ren,sub.
   change (rename_term (fun i=>18+i) ?t) with (up 18 t);repeat rewrite ArithmeticLocalAssignments.assign_up;exact at0.
Qed.
End ArithmeticFusedSymbolicSiteStep.
Print Assumptions ArithmeticFusedSymbolicSiteStep.witness.
