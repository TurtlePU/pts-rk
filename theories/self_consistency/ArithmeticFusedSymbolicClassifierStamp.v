(** Give the callee's open classifier its own lexical decoration. Its
    root has grade zero because it is typed by a sort. Occurrences of the
    bound variable retain the grade of the actual domain. *)
From Stdlib Require Import Lists.List.
From PTSrk.SelfConsistency Require Import StructuralCodes ElementaryArithmeticSyntax ElementaryArithmetic ArithmeticEquality ArithmeticLogicalDeductions
 ArithmeticArgumentPruning ArithmeticCheckerProgram ArithmeticCapturedBetaEndpoint ArithmeticOrderDeductions ArithmeticDomainDeductions ArithmeticInductionSyntax ArithmeticDomainSyntax ArithmeticBinaryConstructors
 ArithmeticHereditaryNormalSetup ArithmeticHereditaryNormalSyntax ArithmeticTypedEnvironmentSyntax ArithmeticWorkerBodyLabelledLambda
 ArithmeticSelectedStampWitness ArithmeticSelectedStampStorage ArithmeticSelectedStampTyping ArithmeticSelectedStampSynthesis
 ArithmeticSelectedStampInduction ArithmeticSelectedStampLeaves ArithmeticSelectedDeclarationHead ArithmeticSelectedStampSupply ArithmeticRankStampChildren
 ArithmeticRankStampWitness ArithmeticSelectedStampProgram ArithmeticLambdaClassifierComponents ArithmeticTypedSourceProductTyping ArithmeticSourceModelWitnesses.
Module ArithmeticFusedSymbolicClassifierStamp.
Import ListNotations StructuralCodes ElementaryArithmeticSyntax.ElementaryArithmeticSyntax ElementaryArithmetic.ElementaryArithmetic
 ArithmeticLogicalDeductions.ArithmeticLogicalDeductions ArithmeticOrderDeductions.ArithmeticOrderDeductions
 ArithmeticCheckerProgram.ArithmeticCheckerProgram ArithmeticBinaryConstructors.ArithmeticBinaryConstructors ArithmeticSelectedStampWitness.ArithmeticSelectedStampWitness.
Local Abbreviation rn:=rename_term. Local Abbreviation mv:=ArithmeticSourceModelWitnesses.extends.
Local Abbreviation ready:=ArithmeticSelectedStampLeaves.ready. Local Abbreviation frame S1 X:=(ArithmeticSelectedDeclarationHead.inputs S1 (prefixes X)(obs X)).
Local Abbreviation parts:=ArithmeticTypedSourceProductTyping.components. Local Abbreviation typ:=ArithmeticTypedEnvironmentSyntax.typing.
Local Abbreviation nf:=ArithmeticHereditaryNormalSyntax.normal. Local Abbreviation sorted:=ArithmeticWorkerBodyLabelledLambda.sorted.
Local Abbreviation xt:=(binary GExtend). Local Abbreviation pi:=(binary TPi). Local Abbreviation lam:=(binary TLam).
Local Abbreviation sel:=ArithmeticSelectedStampStorage.sel.
Local Ltac field H:=first [exact H|exact (and_left _ _ _ H)|let v:=constr:(and_right _ _ _ H) in field v].

Definition marked X n D A B i l h:=And (payload X (Succ n)(xt D A)B Zero l h)(sel (obs X)(selections X)(Succ n)Zero B l i).
Lemma marked_ren X n D A B i l h f:
 rename_formula f (marked X n D A B i l h)=marked (ren f X)(rn f n)(rn f D)(rn f A)(rn f B)(rn f i)(rn f l)(rn f h).
Proof. unfold marked,sel;cbn [rename_formula];rewrite payload_ren,binary_rename,ArithmeticSelectedStampProgram.selected_rename;reflexivity. Qed.

Definition at_components G X S1 n D A B c a i b j Z (M:derives G (ready X))(S:derives G (frame S1 X))
 (p:derives G (parts (obs X)n D A B c a i b j))
 (go:forall J f l h,mv G J f->derives J (marked (ren f X)(rn f n)(rn f D)(rn f A)(rn f B)(rn f i)l h)->derives J (rename_formula f Z)):derives G Z.
Proof.
 assert (B0:derives G (output X (Succ n)(xt D A)B Zero)).
 { eapply (ArithmeticSelectedStampTyping.top _ X (Succ B) (Succ n)(xt D A)B b);[|apply reflexive|field p|field p].
   unfold ArithmeticSelectedStampInduction.prior,ArithmeticInductionSyntax.before;apply all_intro,imp_intro,imp_intro;do 2 apply under.
   exact (ArithmeticDomainDeductions.fresh_all G _ (ArithmeticSelectedStampSynthesis.rows G X S1 M S)). }
 eapply open_output;[exact B0|];intros J f m l h mb.
 pose proof (m _ p) as q;rewrite ArithmeticTypedSourceProductTyping.components_rename in q.
 pose proof (m _ S) as shift;rewrite ArithmeticSelectedDeclarationHead.inputs_ren in shift.
 rewrite binary_rename in mb;eapply (go J f l h m);apply and_intro;[exact mb|].
 eapply choose;[eapply and_right;eapply and_right;exact mb|apply zero| |apply zero|].
 - eapply (ArithmeticRankStampChildren.num_width _ _ _ _ 1);field q.
 - eapply (ArithmeticSelectedDeclarationHead.introduce _ _ _ _ _ _ _ (rn f a));[exact shift|field q|apply and_intro;field q].
Qed.

Theorem at_callee G P n D A B body c i Z (M:derives G (ArithmeticHereditaryNormalSetup.conditions P))
 (N:derives G (nf P n (lam A body)))(T:derives G (typ P n D (lam A body)(pi A B)))
 (PN:derives G (nf P n (pi A B)))(PT:derives G (typ P n D (pi A B)(unary TSort c)))
 (num:derives G (ArithmeticWorkerBodyLabelledLambda.number P c i))
 (go:forall J f X a j b k l h,mv G J f->obs X=ArithmeticHereditaryNormalSetup.rename_parameters f P->
  derives J (ready X)->derives J (parts (obs X)(rn f n)(rn f D)(rn f A)(rn f B)(rn f i)a j b k)->
  derives J (marked X (rn f n)(rn f D)(rn f A)(rn f B)j l h)->derives J (rename_formula f Z)):derives G Z.
Proof.
 eapply (ArithmeticSelectedStampSupply.supply G P);[exact M|];intros J f S1 F R V H m Y0 ready0 shifted room tables.
 pose (X:=Settings (ArithmeticHereditaryNormalSetup.rename_parameters f P) F R V H).
 pose proof (m _ N) as nl;rewrite ArithmeticHereditaryNormalSyntax.normal_rename,binary_rename in nl.
 pose proof (m _ T) as tl;rewrite ArithmeticTypedEnvironmentSyntax.typing_rename,!binary_rename in tl.
 pose proof (m _ PN) as pn;rewrite ArithmeticHereditaryNormalSyntax.normal_rename,binary_rename in pn.
 pose proof (m _ PT) as pt;rewrite ArithmeticTypedEnvironmentSyntax.typing_rename,binary_rename,ArithmeticArgumentPruning.unary_rename in pt.
 pose proof (m _ num) as nn;rewrite ArithmeticWorkerBodyLabelledLambda.number_rename in nn.
 eapply (ArithmeticLambdaClassifierComponents.at_product J (obs X)(rn f n)(rn f D)(rn f A)(rn f body)(pi (rn f A)(rn f B))(rn f B)(rn f c)(rn f i));
 [exact (and_left _ _ _ ready0)|exact nl|exact tl|exact pn|exact pt|exact nn|apply eq_reflexivity|].
 intros K g a j b k mg source;pose (Y:=ren g X).
 pose proof (mg _ ready0) as ready1;rewrite ArithmeticSelectedStampLeaves.ready_ren in ready1.
 pose proof (mg _ shifted) as shifted1;rewrite ArithmeticSelectedDeclarationHead.inputs_ren in shifted1.
 pose (p:=and_left _ _ _ source).
 eapply (at_components K Y _ _ _ _ _ _ a j b k);[exact ready1|exact shifted1|exact p|].
 intros I h l flag mh mb;pose (act:=fun x=>h(g(f x))).
 rewrite !ArithmeticDomainSyntax.rename_formula_comp.
 eapply (go I act (ren h Y)(rn h a)(rn h j)(rn h b)(rn h k)l flag).
 - intros U u;pose proof (mh _ (mg _ (m _ u))) as v;rewrite !ArithmeticDomainSyntax.rename_formula_comp in v;exact v.
 - change (ArithmeticHereditaryNormalSetup.rename_parameters h (ArithmeticHereditaryNormalSetup.rename_parameters g (ArithmeticHereditaryNormalSetup.rename_parameters f P))=ArithmeticHereditaryNormalSetup.rename_parameters act P);rewrite !ArithmeticCapturedBetaEndpoint.model_comp;reflexivity.
 - pose proof (mh _ ready1) as r;rewrite ArithmeticSelectedStampLeaves.ready_ren in r;exact r.
 - pose proof (mh _ p) as pp;rewrite ArithmeticTypedSourceProductTyping.components_rename in pp;rewrite !ArithmeticEquality.rename_term_comp in pp;exact pp.
 - rewrite !ArithmeticEquality.rename_term_comp in mb;exact mb.
Qed.
End ArithmeticFusedSymbolicClassifierStamp.
Print Assumptions ArithmeticFusedSymbolicClassifierStamp.at_components.
Print Assumptions ArithmeticFusedSymbolicClassifierStamp.at_callee.
