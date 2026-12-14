(** Re-enter a retained binder with its original substitution table, its
    original readback table, and its original sweep observer. The only
    fresh arithmetic witnesses are the smaller scripts and finite histories. *)
From PTSrk.SelfConsistency Require Import StructuralCodes ElementaryArithmeticSyntax ElementaryArithmetic ArithmeticEquality ArithmeticLogicalDeductions
 ArithmeticCheckerProgram ArithmeticHereditaryNormalSetup ArithmeticCapturedBinderRead ArithmeticCapturedPairedBinders ArithmeticFusedSymbolicRecursiveBinder
 ArithmeticFusedSymbolicFixedHistory ArithmeticFusedSymbolicPlateauSweep ArithmeticGreedyProductProjection ArithmeticParallelPassObservation ArithmeticBinaryConstructors
 ArithmeticNormalHistorySyntax ArithmeticSourceModelWitnesses ArithmeticSourceStageSelection ArithmeticCapturedBetaEndpoint ArithmeticDomainSyntax.
Module ArithmeticFusedSymbolicFixedCell.
Import StructuralCodes ElementaryArithmeticSyntax.ElementaryArithmeticSyntax ElementaryArithmetic.ElementaryArithmetic ArithmeticEquality.ArithmeticEquality ArithmeticLogicalDeductions.ArithmeticLogicalDeductions
 ArithmeticCheckerProgram.ArithmeticCheckerProgram ArithmeticHereditaryNormalSetup.ArithmeticHereditaryNormalSetup.
Local Abbreviation rn:=rename_term. Local Abbreviation ren:=ArithmeticParallelPassObservation.ren. Local Abbreviation mv:=ArithmeticSourceModelWitnesses.extends.
Local Abbreviation cell:=ArithmeticFusedSymbolicRecursiveBinder.cell. Local Abbreviation children:=ArithmeticFusedSymbolicRecursiveBinder.children.
Local Abbreviation binder:=ArithmeticCapturedBinderRead.binder. Local Abbreviation node:=ArithmeticCapturedBinderRead.node.
Local Abbreviation frm:=ArithmeticParallelPassObservation.frame. Local Abbreviation hist:=ArithmeticNormalHistorySyntax.history.
Local Ltac field H:=first [exact H|exact (and_left _ _ _ H)|let a:=constr:(and_right _ _ _ H) in field a].
Lemma frame_comp p f g:frm (ren g (ren f p))=frm (ren (fun i=>g(f i))p).
Proof. unfold frm,ren;rewrite !ArithmeticEquality.rename_term_comp;reflexivity. Qed.
Definition descend G Q pass mode n k U t A B raw h val rounds H X (mq:derives G (conditions Q))
 (entry:derives G (cell Q pass n k U t raw h val rounds H))(shape:derives G (Eq t(binder mode A B)))
 (use:forall J f p L C,mv G J f->derives J (children (rename_parameters f Q)(ren f pass) mode (rn f n)(rn f k)(rn f U)(rn f A)(rn f B)
 (rn f raw)(rn f h)(rn f val)(rn f rounds)p L C)->derives J (rename_formula f X)):derives G X.
Proof.
 eapply (ArithmeticCapturedPairedBinders.one G Q mode n k U t A B raw h val X mq shape);[field entry|]. intros J f p m fields.
 pose proof (m _ entry) as en;rewrite ArithmeticFusedSymbolicRecursiveBinder.cell_ren in en.
 pose (tag0:=ArithmeticBinaryConstructors.tag(node mode)).
 pose (pm:=and_left _ _ _ en).
 assert (base:derives J (hist (rn f(pass 0))(rn f(pass 5))(rn f n)(binder mode (p 1)(p 2))(rn f val)(rn f rounds)(rn f H))).
 { eapply (ArithmeticFusedSymbolicPlateauSweep.rename_history J (ren f pass));[exact (and_left _ _ _ fields)|apply eq_reflexivity|field en]. }
 pose (project:=ArithmeticFusedSymbolicFixedHistory.project mode J (ren f pass)(rn f n)(p 1)(p 2)(rn f val)(rn f rounds)(rn f H)pm base).
 eapply (ArithmeticGreedyProductProjection.Binder.open_projected tag0);[exact project|]. intros K g a b L C m1 view;rewrite ArithmeticDomainSyntax.rename_formula_comp.
 pose proof (m1 _ fields) as fs;rewrite ArithmeticCapturedPairedBinders.fields_ren,ArithmeticCapturedBetaEndpoint.model_comp in fs;repeat rewrite ArithmeticEquality.rename_term_comp in fs.
 pose proof (m1 _ pm) as fm;rewrite ArithmeticParallelPassObservation.frame_rename,frame_comp in fm.
 unfold ren in view;repeat rewrite ArithmeticEquality.rename_term_comp in view.
 eapply (use K (fun i=>g(f i))(ren g p)L C (ArithmeticSourceStageSelection.compose _ _ _ _ _ m m1));
 eapply ArithmeticFusedSymbolicRecursiveBinder.complete;[exact fs|exact fm|exact view].
Qed.
End ArithmeticFusedSymbolicFixedCell.
Print Assumptions ArithmeticFusedSymbolicFixedCell.descend.
