(** The two compact outputs for the same original declaration are obtained
    together with the ordinary unit shifts of both old entries. *)
From Stdlib Require Import Lists.List Lia.
From PTSrk.SelfConsistency Require Import ElementaryArithmeticSyntax ElementaryArithmetic ArithmeticEquality
 ArithmeticDomainSyntax ArithmeticLogicalDeductions ArithmeticFormulaActions ArithmeticClauseFormula
 ArithmeticLocalAssignments ArithmeticWitnessAssignments ArithmeticBoundedQuantifierBlocks ArithmeticBoundedClauseSyntax
 ArithmeticHereditaryNormalSyntax ArithmeticTypedEnvironmentSyntax ArithmeticHereditaryNaturalitySetup
 ArithmeticWorkerConstructionSetup ArithmeticOffsetEnvironmentSetup ArithmeticFusedZeroFrameWitnesses ArithmeticFusedZeroFrameProvider
 ArithmeticFusedRankOneReplaySyntax ArithmeticFusedClosureBudget ArithmeticFusedAtomicAppendBudget ArithmeticFusedCapturedReindexRow.
Module ArithmeticFusedCapturedReindexRows.
Import ListNotations ElementaryArithmeticSyntax.ElementaryArithmeticSyntax ElementaryArithmetic.ElementaryArithmetic
 ArithmeticEquality.ArithmeticEquality ArithmeticLogicalDeductions.ArithmeticLogicalDeductions
 ArithmeticFormulaActions.ArithmeticFormulaActions ArithmeticClauseFormula.ArithmeticClauseFormula
 ArithmeticBoundedQuantifierBlocks.ArithmeticBoundedQuantifierBlocks.
Module R:=ArithmeticFusedCapturedReindexRow.ArithmeticFusedCapturedReindexRow.
Module C:=ArithmeticWorkerConstructionSetup.ArithmeticWorkerConstructionSetup.
Module T:=ArithmeticHereditaryNaturalitySetup.ArithmeticHereditaryNaturalitySetup.
Local Abbreviation K:=C.source.
Local Abbreviation tr:=C.transport.
Local Abbreviation b:=ArithmeticFusedAtomicAppendBudget.budget.
Local Abbreviation val:=ArithmeticFusedRankOneReplaySyntax.sibling.
Local Abbreviation stored:=ArithmeticFusedClosureBudget.stored.
Local Abbreviation get:=ArithmeticTypedEnvironmentSyntax.get.
Local Abbreviation run:=ArithmeticTypedEnvironmentSyntax.replaced.
Local Abbreviation normal:=ArithmeticHereditaryNormalSyntax.environment.
Local Abbreviation rn:=rename_term.
Local Abbreviation move:=ArithmeticFusedZeroFrameWitnesses.move.

Definition with_pair G W L J m q n k E F a x v c i B (h:derives G (R.inputs W L J m n k F a))
 (credit:derives G (Le (Succ q) m)) (sv:derives G (stored (val m) q v)) (ne:derives G (normal (K W) n E))
 (bi:derives G (Le (Succ i) k)) (gx:derives G (get (K W) E i x)) (rv:derives G (run (K W) Zero n E a v))
 (bc:derives G (Le c n)) (mp:derives G (T.mapped (tr W) c E F))
 (next:forall H f,move G H f->forall y z,derives H (Le y (b (rn f m)))->derives H (Le z (b (rn f m)))->
  derives H (get (K (C.rename_parameters f W)) (rn f F) (rn f i) y)->
  derives H (run (K (C.rename_parameters f W)) Zero (Succ (rn f n)) (rn f F) (rn f a) z)->
  derives H (T.shifted (tr (C.rename_parameters f W)) (rn f c) (rn f x) y)->
  derives H (T.shifted (tr (C.rename_parameters f W)) (rn f c) (rn f v) z)->derives H (rename_formula f B)):derives G B.
Proof.
 eapply (R.lookup G W L J m n k E F i x c a B h bi gx mp);intros H f mv y by0 gy sy.
 pose proof (mv _ h) as hh;rewrite R.inputs_ren in hh.
 pose proof (mv _ sv) as vv;rewrite ArithmeticFusedClosureBudget.stored_ren,ArithmeticFusedRankOneReplaySyntax.sibling_ren in vv.
 pose proof (mv _ ne) as nn;rewrite ArithmeticHereditaryNormalSyntax.environment_rename in nn.
 pose proof (mv _ rv) as rr;rewrite ArithmeticTypedEnvironmentSyntax.replaced_rename in rr.
 pose proof (mv _ mp) as pp;rewrite T.mapped_rename in pp.
 eapply (R.replacement H (C.rename_parameters f W) (ArithmeticOffsetEnvironmentSetup.rename_parameters f L)
   (R.N.rename_parameters f J) (rn f m) (rn f q) (rn f n) (rn f k) (rn f E) (rn f F) (rn f a) (rn f v) (rn f c)
   (rename_formula f B) hh (mv _ credit) vv nn rr (mv _ bc) pp);intros D g mv1 z bz rz sz.
 pose (j:=fun k=>g (f k)).
 assert (co:C.rename_parameters g (C.rename_parameters f W)=C.rename_parameters j W).
 { unfold C.rename_parameters;rewrite (C.map_parameters_compose W (rn g) (rn f));apply C.map_parameters_ext;intro t;exact (rename_term_comp t g f). }
 pose proof (mv1 _ gy) as yy;rewrite ArithmeticTypedEnvironmentSyntax.get_rename in yy.
 pose proof (mv1 _ sy) as sh;rewrite T.shifted_rename in sh.
 pose proof (mv1 _ by0) as by1;cbn [rename_formula] in by1;rewrite ArithmeticFusedAtomicAppendBudget.budget_ren in by1.
 rewrite ArithmeticDomainSyntax.rename_formula_comp.
 eapply (next D j (ArithmeticFusedZeroFrameProvider.compose G H D f g mv mv1) (rn g y) z).
 all:try rewrite <-co.
 all:unfold j;rewrite <-?(rename_term_comp _ g f).
 - exact by1.
 - exact bz.
 - exact yy.
 - exact rz.
 - exact sh.
 - exact sz.
Defined.

Definition point W n F a x v c i y z:=And (get (K W) F i y)
 (And (run (K W) Zero (Succ n) F a z) (And (T.shifted (tr W) c x y) (T.shifted (tr W) c v z))).
Definition result W m n F a x v c i:=exists_block 2 (b m)
 (point (C.up_parameters 2 W) (up 2 n) (up 2 F) (up 2 a) (up 2 x) (up 2 v) (up 2 c) (up 2 i) (Var 1) (Var 0)).
Lemma point_ren W n F a x v c i y z f:rename_formula f (point W n F a x v c i y z)=
 point (C.rename_parameters f W) (rn f n) (rn f F) (rn f a) (rn f x) (rn f v) (rn f c) (rn f i) (rn f y) (rn f z).
Proof. unfold point;cbn [rename_formula];rewrite ArithmeticTypedEnvironmentSyntax.get_rename,ArithmeticTypedEnvironmentSyntax.replaced_rename,!T.shifted_rename;reflexivity. Qed.
Lemma point_sub W n F a x v c i y z f:subst_formula f (point W n F a x v c i y z)=
 point (C.subst_parameters f W) (subst_term f n) (subst_term f F) (subst_term f a) (subst_term f x) (subst_term f v)
 (subst_term f c) (subst_term f i) (subst_term f y) (subst_term f z).
Proof. unfold point;cbn [subst_formula];rewrite ArithmeticTypedEnvironmentSyntax.get_subst,ArithmeticTypedEnvironmentSyntax.replaced_subst,!T.shifted_subst;reflexivity. Qed.
Lemma result_ren W m n F a x v c i f:rename_formula f (result W m n F a x v c i)=
 result (C.rename_parameters f W) (rn f m) (rn f n) (rn f F) (rn f a) (rn f x) (rn f v) (rn f c) (rn f i).
Proof. unfold result;rewrite ArithmeticBoundedClauseSyntax.block_rename,point_ren,C.up_parameters_rename,
 !ArithmeticBoundedClauseSyntax.up_rename,ArithmeticFusedAtomicAppendBudget.budget_ren;reflexivity. Qed.
Definition pack G W m n F a x v c i y z (by0:derives G (Le y (b m))) (bz:derives G (Le z (b m)))
 (p:derives G (point W n F a x v c i y z)):derives G (result W m n F a x v c i).
Proof.
 unfold result;eapply (ArithmeticWitnessAssignments.witnesses _ 2 _ _ (fun j=>match j with 0=>z|_=>y end)).
 - intros [|[|j]] hj;cbn;try lia;assumption.
 - rewrite point_sub,C.parameters_assign,!ArithmeticLocalAssignments.assign_up;exact p.
Defined.
Definition pair G W L J m q n k E F a x v c i (h:derives G (R.inputs W L J m n k F a))
 (credit:derives G (Le (Succ q) m)) (sv:derives G (stored (val m) q v)) (ne:derives G (normal (K W) n E))
 (bi:derives G (Le (Succ i) k)) (gx:derives G (get (K W) E i x)) (rv:derives G (run (K W) Zero n E a v))
 (bc:derives G (Le c n)) (mp:derives G (T.mapped (tr W) c E F)):derives G (result W m n F a x v c i).
Proof.
 eapply (with_pair G W L J m q n k E F a x v c i _ h credit sv ne bi gx rv bc mp);intros H f mv y z by0 bz gy rz sy sz.
 rewrite result_ren;eapply (pack H _ _ _ _ _ _ _ _ _ y z);[exact by0|exact bz|].
 apply and_intro;[exact gy|apply and_intro;[exact rz|apply and_intro;assumption]].
Defined.
End ArithmeticFusedCapturedReindexRows.
Print Assumptions ArithmeticFusedCapturedReindexRows.with_pair.
Print Assumptions ArithmeticFusedCapturedReindexRows.pair.
