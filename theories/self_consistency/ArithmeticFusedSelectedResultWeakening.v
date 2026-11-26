(** The two prices of a product weakened across an arbitrary typed
    declaration agree with independently observed prices in its extension. *)
From Stdlib Require Import Lists.List.
From PTSrk.SelfConsistency Require Import StructuralCodes ElementaryArithmeticSyntax ElementaryArithmetic ArithmeticEquality ArithmeticLogicalDeductions ArithmeticOrderDeductions ArithmeticSuccessorDeductions
 ArithmeticCheckerProgram ArithmeticCheckerFacts ArithmeticTypedEnvironmentSyntax ArithmeticHereditaryNormalSetup ArithmeticHereditaryNormalSyntax ArithmeticNormalizedProgram ArithmeticFactTransport
 ArithmeticFreshProductGrades ArithmeticWorkerBodyLabelledLambda ArithmeticRankedLookupInterfaces ArithmeticTypedInsertion ArithmeticTypedSourceWeakening ArithmeticTypingShiftSetup
 ArithmeticTypingShiftCarrier ArithmeticShiftNodeView ArithmeticRankedSubstitutionOffset ArithmeticBoundedQuantifierBlocks ArithmeticQuantifierBlocks ArithmeticClauseFormula
 ArithmeticBinaryConstructors ArithmeticFusedPathDeclarationSquareRows ArithmeticFusedPathDeclarationNeutralSquare ArithmeticTypedSourceTransfer ArithmeticFusedPathDeclarationRootProduct
 ArithmeticGreedyClassifierGrades ArithmeticSelectedStampPrefixSupply ArithmeticSelectedDeclarationHead ArithmeticSourceModelWitnesses.
Module ArithmeticFusedSelectedResultWeakening.
Import ListNotations StructuralCodes ElementaryArithmeticSyntax.ElementaryArithmeticSyntax ElementaryArithmetic.ElementaryArithmetic ArithmeticEquality.ArithmeticEquality
 ArithmeticLogicalDeductions.ArithmeticLogicalDeductions ArithmeticOrderDeductions.ArithmeticOrderDeductions ArithmeticCheckerProgram.ArithmeticCheckerProgram ArithmeticCheckerFacts.ArithmeticCheckerFacts
 ArithmeticHereditaryNormalSetup.ArithmeticHereditaryNormalSetup.
Module S:=ArithmeticTypingShiftSetup.ArithmeticTypingShiftSetup.
Local Abbreviation rn:=rename_term. Local Abbreviation mv:=ArithmeticSourceModelWitnesses.extends.
Local Abbreviation wit:=ArithmeticFusedPathDeclarationSquareRows.witness. Local Abbreviation wm:=ArithmeticFusedPathDeclarationNeutralSquare.wmove.
Local Abbreviation pi:=(binary TPi). Local Abbreviation xt:=(binary GExtend). Local Abbreviation sort:=(unary TSort).
Local Abbreviation ty:=ArithmeticTypedEnvironmentSyntax.typing. Local Abbreviation nf:=ArithmeticHereditaryNormalSyntax.normal.
Local Abbreviation ranks:=ArithmeticRankedLookupInterfaces.grades. Local Abbreviation sorted:=ArithmeticWorkerBodyLabelledLambda.sorted. Local Abbreviation models:=ArithmeticTypedSourceTransfer.models.
Local Abbreviation src:=ArithmeticTypedSourceWeakening.source. Local Abbreviation dst:=ArithmeticTypedSourceWeakening.target.
Local Abbreviation op F k t y:=(fact(S.shift_table F)(Succ(S.shift_bound F))Shift[k;t;y]).
Local Ltac eqs:=repeat first [split|exact tt|apply eq_reflexivity|assumption].
Local Ltac get h:=first [exact h|exact(and_left _ _ _ h)|let v:=constr:(and_right _ _ _ h)in get v].
Local Ltac lift m h law:=let z:=fresh in pose proof(m _ h)as z;rewrite law in z;exact z.
Definition named G F n D t T k y (M:derives G(S.conditions F))(rd:derives G(ty(src F)n D t T))(cut:derives G(Le k n))(old:wit G Shift[k;t;y]):derives G(op F k t y).
Proof.
 destruct old as [W [R [mr raw]]];eapply ex_elim;[exact(ArithmeticTypingShiftCarrier.subject_shift G F n D t T k M cut rd)|].
 unfold shift_formula;rewrite fact_rename;cbn [map].
 match goal with |-derives (?V::?L) _=>pose(m:=ArithmeticSourceModelWitnesses.under_binder G V);pose(e:=and_right _ _ _ (and_right _ _ _ (here L V)))end.
 pose proof(m _ (S.shift_original G F M))as here0;rewrite model_rename in here0;pose proof(m _ mr)as m0;rewrite model_rename in m0.
 pose(cross:=ArithmeticRankedSubstitutionOffset.agree _ _ _ _ _ (rn Datatypes.S k)(rn Datatypes.S t)(Var 0)(rn Datatypes.S y)here0 m0 e ltac:(lift m raw fact_rename)).
 eapply ArithmeticFactTransport.transport;[|exact e];eqs.
Qed.
Definition pieces G W R A B L H (M:derives G(model W R(Succ W)))(action:derives G(fact R(Succ W)Shift[Zero;pi A B;pi L H])):
 derives G(And(fact R(Succ W)Shift[Zero;A;L])(fact R(Succ W)Shift[Succ Zero;B;H])).
Proof.
 eapply(ArithmeticBoundedQuantifierBlocks.eliminate 2 W);[|exact(ArithmeticShiftNodeView.node_view G ArithmeticBinaryConstructors.PiNode W R Zero A B(pi L H)M action)].
 unfold ArithmeticQuantifierBlocks.raise;cbn [rename_formula];rewrite !fact_rename.
 match goal with |-derives (?F::?K) _=>pose(info:=here K F);pose proof(and_left _ _ _ info)as eq0 end.
 unfold ArithmeticClauseFormula.up in eq0;rewrite ArithmeticBinaryConstructors.binary_rename in eq0.
 pose(l:=symmetry _ _ _ (ArithmeticBinaryConstructors.binary_first _ _ _ _ _ _ eq0));pose(r:=symmetry _ _ _ (ArithmeticBinaryConstructors.binary_second _ _ _ _ _ _ eq0)).
 apply and_intro;eapply ArithmeticFactTransport.transport;[|exact(and_left _ _ _ (and_right _ _ _ info))| |exact(and_right _ _ _ (and_right _ _ _ info))];eqs.
Qed.
Definition at_frame G F Y n D U g q A B L H a i b j c x d y (M:derives G(S.conditions F))(N:derives G(models Y))
 (binder:derives G(sorted(src F)n D U g q))(normal:derives G(nf(src F)n U))
 (before:derives G(ranks(src F)n D A B a i b j))(after:derives G(ranks Y(Succ n)(xt D U)L H c x d y))
 (op:wit G Shift[Zero;pi A B;pi L H]):derives G(And(Eq i x)(Eq j y)).
Proof.
 destruct op as [W [R [mr sh]]];pose(kids:=pieces G W R A B L H mr sh).
 pose(insert:=ArithmeticTypedInsertion.construct G F n D U g q M(and_left _ _ _ binder)normal(and_right _ _ _ binder)).
 eapply(ArithmeticFusedPathDeclarationRootProduct.compare G(dst F)Y(Succ n)(xt D U)L H a i b j c x d y);[apply and_intro;[exact(S.target_original _ _ M)|exact(S.target_auxiliary _ _ M)]|exact N| |exact after].
 eapply(ArithmeticFreshProductGrades.components G F n D Zero(xt D U)A B L H a i b j M(and_left _ _ _ insert)before).
 - eapply(named G F n D A(sort a)Zero L M(and_left _ _ _ (and_left _ _ _ before))(zero _ _));exists W,R;split;[exact mr|exact(and_left _ _ _ kids)].
 - eapply(named G F(Succ n)(xt D A)B(sort b)(Succ Zero)H M(and_left _ _ _ (and_right _ _ _ before))(ArithmeticSuccessorDeductions.successor_monotone _ _ _ (zero _ _)));exists W,R;split;[exact mr|exact(and_right _ _ _ kids)].
Qed.
Theorem compare G P Y n D U g q A B L H a i b j c x d y (M:derives G(conditions P))(N:derives G(models Y))
 (binder:derives G(sorted P n D U g q))(normal:derives G(nf P n U))
 (before:derives G(ranks P n D A B a i b j))(after:derives G(ranks Y(Succ n)(xt D U)L H c x d y))
 (op:wit G Shift[Zero;pi A B;pi L H]):derives G(And(Eq i x)(Eq j y)).
Proof.
 eapply(ArithmeticSelectedStampPrefixSupply.supply G P _ M);intros J f F O m frame0 _ _.
 pose(inc:=and_left _ _ _ (and_right _ _ _ frame0)). cbn [rename_formula].
 pose proof(m _ after)as later;rewrite ArithmeticRankedLookupInterfaces.grades_ren,ArithmeticBinaryConstructors.binary_rename in later.
 pose(action:=wm _ _ _ _ _ m op);cbn [map] in action;rewrite !ArithmeticBinaryConstructors.binary_rename in action.
 refine(at_frame J F(rename_parameters f Y)(rn f n)(rn f D)(rn f U)(rn f g)(rn f q)(rn f A)(rn f B)(rn f L)(rn f H)(rn f a)(rn f i)(rn f b)(rn f j)(rn f c)(rn f x)(rn f d)(rn f y)
 (and_left _ _ _ frame0)ltac:(lift m N ArithmeticTypedSourceTransfer.models_rename) _ _ _ later action).
 - eapply ArithmeticGreedyClassifierGrades.lift_sort;[exact inc|lift m binder ArithmeticWorkerBodyLabelledLambda.sorted_rename].
 - eapply (ArithmeticTypedSourceTransfer.auxiliary J (rename_parameters f P)(src F) ArithmeticNormalizedProgram.Normal [rn f n;rn f U]);[exact inc|lift m normal ArithmeticHereditaryNormalSyntax.normal_rename].
 - eapply ArithmeticRankedLookupInterfaces.copy;[exact inc|lift m before ArithmeticRankedLookupInterfaces.grades_ren].
Qed.
End ArithmeticFusedSelectedResultWeakening.
Print Assumptions ArithmeticFusedSelectedResultWeakening.compare.
