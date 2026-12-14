(** A non-lambda request from the signed operand table has a variable
    at the head of its entire left spine, on the actual pass carrier. *)
From Stdlib Require Import Lists.List.
From PTSrk.SelfConsistency Require Import ElementaryArithmeticSyntax ElementaryArithmetic ArithmeticEquality ArithmeticLogicalDeductions ArithmeticOrderDeductions
 ArithmeticCheckerProgram ArithmeticCallArguments ArithmeticFusedSelectedQuery ArithmeticFusedSelectedQueryTable ArithmeticFusedSelectedTypedMarkQuery ArithmeticFusedSelectedQuerySource
 ArithmeticFusedSelectedQueryPolicy ArithmeticFusedSelectedOperandLookup ArithmeticFusedSelectedTypedMarkTable ArithmeticFusedOccurrenceCopyRequests ArithmeticFusedOccurrenceCopyHead
 ArithmeticFusedOccurrenceCopySpineDemand ArithmeticFusedOccurrenceCopySpineGenerated ArithmeticFusedOccurrenceCopySpineNeutralSource ArithmeticFusedOccurrenceCopySpineClosed
 ArithmeticDevelopedSourcePolicy ArithmeticDevelopedSourceDecode ArithmeticDevelopedIssuedSource ArithmeticUniformSweepSite ArithmeticLiftedPassRows ArithmeticUniformStampObservers
 ArithmeticSelectedStampWitness ArithmeticHereditaryNormalSetup ArithmeticSuperdevelopmentSubstitutionInduction.
Module ArithmeticDevelopedSignedNeutral.
Import ListNotations ElementaryArithmeticSyntax.ElementaryArithmeticSyntax ElementaryArithmetic.ElementaryArithmetic ArithmeticEquality.ArithmeticEquality ArithmeticLogicalDeductions.ArithmeticLogicalDeductions.
Local Abbreviation rn:=rename_term. Local Abbreviation st:=subst_term. Local Abbreviation rho:=ArithmeticFusedSelectedQueryPolicy.env.
Local Abbreviation sx:=ArithmeticSelectedStampWitness.sub. Local Abbreviation ss:=ArithmeticSuperdevelopmentSubstitutionInduction.sub.
Local Abbreviation permit:=ArithmeticDevelopedSourcePolicy.permission. Local Abbreviation allow:=ArithmeticUniformSweepSite.allowed.
Local Abbreviation aux:=ArithmeticFusedSelectedOperandLookup.aux. Local Abbreviation cell:=ArithmeticFusedSelectedQuery.cell. Local Abbreviation code:=ArithmeticFusedSelectedQuery.code.
Local Abbreviation cap:=ArithmeticFusedSelectedQuerySource.cap. Local Abbreviation prior:=ArithmeticFusedSelectedTypedMarkQuery.value. Local Abbreviation shape:=ArithmeticFusedOccurrenceCopyHead.shape.
Local Abbreviation inert:=ArithmeticFusedOccurrenceCopySpineClosed.inert. Local Abbreviation rank:=ArithmeticUniformStampObservers.rank_size.
Local Ltac get H:=first[exact H|exact(and_left _ _ _ H)|let a:=constr:(and_right _ _ _ H)in get a].
Theorem signed G X Z n t l i j B (checker:derives G(ArithmeticHereditaryNormalSetup.conditions(ArithmeticSelectedStampWitness.obs X)))
 (graph:derives G(ArithmeticFusedSelectedTypedMarkTable.model X Z))(source:derives G(prior X Z(code Zero n t l i j)))
 (bound:derives G(Le t B))(neutral:derives G(Not(shape true t))):derives G(inert B t).
Proof.
 eapply ArithmeticFusedSelectedTypedMarkQuery.open_value;[exact source|];intros K f s m h.
 pose proof(and_left _ _ _ h)as ident;rewrite ArithmeticFusedSelectedQueryTable.code_ren in ident.
 pose(eq:=ArithmeticCallArguments.argument K ArithmeticCheckerProgram.Context ArithmeticCheckerProgram.Context [Zero;rn f n;rn f t;rn f l;rn f i;rn f j][Zero;s 0;s 2;s 3;s 7;s 9]2 ident).
 rewrite ArithmeticFusedOccurrenceCopySpineClosed.inert_ren.
 eapply ArithmeticFusedOccurrenceCopySpineGenerated.change;[apply symmetry;exact eq|].
 eapply(ArithmeticFusedOccurrenceCopySpineNeutralSource.neutral_checked K(ArithmeticSelectedStampWitness.ren f X)(rn f Z)(s 0)(s 1)(s 2)(s 4)(s 5)(s 3)(rn f B)).
 - pose proof(m _ checker)as c;rewrite ArithmeticHereditaryNormalSetup.conditions_rename in c;exact c.
 - pose proof(m _ graph)as c;rewrite ArithmeticFusedSelectedTypedMarkTable.model_ren in c;exact c.
 - eapply and_left;eapply and_right;exact h.
 - eapply ArithmeticOrderDeductions.left_equality;[exact eq|exact(m _ bound)].
 - apply imp_intro;eapply imp_elim;[apply under;pose proof(m _ neutral)as c;cbn[Not rename_formula]in c;rewrite ArithmeticFusedOccurrenceCopyHead.shape_ren in c;exact c|].
   pose proof(eq_subst _ _ _ (shape true(Var 0))(under K (shape true(s 2)) _ (symmetry _ _ _ eq)))as transfer.
   unfold inst in transfer;rewrite !ArithmeticFusedOccurrenceCopyHead.shape_sub in transfer;apply transfer,here.
Qed.
Theorem at_site G X Z P w base Q U D V T oh th p q n t l i j
 (R:derives G(allow(permit X Z P w base Q U D V T oh th)p q))(H:derives G(cell(aux p)Zero n t l i j))
 (B:derives G(Le t(rank p)))(N:derives G(Not(shape true t))):derives G(ArithmeticFusedOccurrenceCopySpineDemand.eligible p t).
Proof.
 pose(S:=ArithmeticDevelopedSourceDecode.at_site G X Z P w base Q U D V T oh th p q R).
 pose(f:=rho p);pose(Y:=sx f X);pose(z:=st f Z);pose(w':=ss f w);pose(W:=cap Y w').
 pose(a:=aux p);pose(o:=ArithmeticFusedSelectedQuery.store a(st f U)W).
 pose(raw:=ArithmeticDevelopedIssuedSource.transferred G a(st f U)W Zero n t l i j ltac:(get S) ltac:(get S) H).
 pose proof(ArithmeticFusedSelectedQuery.read G o(ArithmeticFusedSelectedTypedMarkQuery.predicate Y z)Zero n t l i j ltac:(get S) raw)as saved.
 rewrite ArithmeticFusedSelectedTypedMarkQuery.pred_inst in saved.
 eapply(signed G Y z n t l i j);[get S|get S|exact saved|eapply ArithmeticOrderDeductions.transitive;[exact B|apply ArithmeticLiftedPassRows.rank_room]|exact N].
Qed.
End ArithmeticDevelopedSignedNeutral.
Print Assumptions ArithmeticDevelopedSignedNeutral.at_site.
