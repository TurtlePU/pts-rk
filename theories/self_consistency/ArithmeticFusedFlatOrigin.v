(** A computed flat endpoint carries the original proper lambda body and
    its exact domain/codomain grades whenever used again as a function. *)
From Stdlib Require Import Lists.List.
From PTSrk.SelfConsistency Require Import ArithmeticArgumentPruning StructuralCodes ElementaryArithmeticSyntax ElementaryArithmetic ArithmeticEquality ArithmeticLogicalDeductions ArithmeticFormulaActions
 ArithmeticCheckerProgram ArithmeticCheckerFacts ArithmeticClauseFormula ArithmeticQuantifierBlocks ArithmeticBoundedQuantifierBlocks ArithmeticBoundedBlockMapping ArithmeticBoundedClauseSyntax
 ArithmeticBinaryConstructors ArithmeticFactTransport ArithmeticHereditaryNormalSetup ArithmeticHereditaryNormalSyntax ArithmeticTypedEnvironmentSyntax
 ArithmeticFusedBinderAssembly ArithmeticFusedZeroFrameSyntax ArithmeticFusedZeroFrameLeaves ArithmeticFusedZeroFrameProvider ArithmeticFusedZeroFrameWitnesses ArithmeticFusedReturnedOrigin ArithmeticFusedReturnedSpine
 ArithmeticFusedSpineOrigin ArithmeticFusedObservedReturn.
Module ArithmeticFusedFlatOrigin.
Import ListNotations StructuralCodes ElementaryArithmeticSyntax.ElementaryArithmeticSyntax ElementaryArithmetic.ElementaryArithmetic ArithmeticLogicalDeductions.ArithmeticLogicalDeductions
 ArithmeticEquality.ArithmeticEquality ArithmeticCheckerProgram.ArithmeticCheckerProgram ArithmeticClauseFormula.ArithmeticClauseFormula
 ArithmeticQuantifierBlocks.ArithmeticQuantifierBlocks ArithmeticBoundedQuantifierBlocks.ArithmeticBoundedQuantifierBlocks
 ArithmeticHereditaryNormalSetup.ArithmeticHereditaryNormalSetup ArithmeticTypedEnvironmentSyntax.ArithmeticTypedEnvironmentSyntax
 ArithmeticFusedZeroFrameSyntax.ArithmeticFusedZeroFrameSyntax ArithmeticFusedZeroFrameLeaves.ArithmeticFusedZeroFrameLeaves ArithmeticFusedZeroFrameProvider.ArithmeticFusedZeroFrameProvider.
Local Abbreviation nf:=ArithmeticHereditaryNormalSyntax.normal.
Local Abbreviation sort:=(unary TSort).
Local Abbreviation lam:=(binary TLam).
Local Abbreviation pi:=(binary TPi).
Local Abbreviation origin:=ArithmeticFusedReturnedOrigin.origin.
Local Abbreviation grd:=ArithmeticFusedBinderAssembly.grade.
Local Abbreviation rn:=rename_term.
Local Definition act g (w:nat->term):=(fun i=>rn g (w i)).
Local Ltac get H:=first [exact H|exact (and_left _ _ _ H)|let T:=constr:(and_right _ _ _ H) in get T].
Local Ltac eqs:=repeat first [split|exact tt|apply eq_reflexivity|assumption].
Definition data O N Q k C n D E t T c j x V:=And (typing O k C t T) (And (nf O k t) (And (typing O k C T (sort c))
 (And (grd O c j) (And (replaced N Zero n E t x) (And (replaced N Zero n E T V) (And (typing Q n D x V) (nf Q n x))))))).
Lemma data_ren O N Q k C n D E t T c j x V g:rename_formula g (data O N Q k C n D E t T c j x V)=data (rename_parameters g O)(rename_parameters g N)(rename_parameters g Q)
 (rn g k)(rn g C)(rn g n)(rn g D)(rn g E)(rn g t)(rn g T)(rn g c)(rn g j)(rn g x)(rn g V).
Proof. unfold data,grd;cbn [rename_formula];rewrite !typing_rename,!ArithmeticHereditaryNormalSyntax.normal_rename,ArithmeticCheckerFacts.fact_rename,!replaced_rename,
 ArithmeticArgumentPruning.unary_rename;reflexivity. Qed.
Definition tails O Q k C n D t T j V a:=BEx V (And (Eq (shift_term V)(pi (shift_term a)(Var 0))) (origin (rename_parameters Datatypes.S O)(rename_parameters Datatypes.S Q)
 (shift_term k)(shift_term C)(shift_term n)(shift_term D)(shift_term t)(shift_term T)(shift_term j)(shift_term a)(Var 0))).
Definition accepts O Q k C n D t T j x V:=alls 2 x (Imp (Eq (up 2 x)(lam (Var 1)(Var 0)))
 (tails (up_parameters 2 O)(up_parameters 2 Q)(up 2 k)(up 2 C)(up 2 n)(up 2 D)(up 2 t)(up 2 T)(up 2 j)(up 2 V)(Var 1))).
Definition reply G O S w v k C t T c j x V a body (F:=layout O S w) (H:ArithmeticFusedReturnedOrigin.frame G O S w v k C)
 (D:derives G (data O (terminal F)(destination F) k C (v 12)(v 13)(v 14) t T c j x V)) (L:derives G (Eq x (lam a body))):
 derives G (tails O (destination F) k C (v 12)(v 13) t T j V a).
Proof.
 pose proof (ArithmeticFusedReturnedOrigin.models H destination_model) as mq.
 assert (ty:derives G (typing (destination F)(v 12)(v 13)(lam a body) V)) by (eapply ArithmeticFactTransport.transport;[|get D];eqs).
 assert (no:derives G (nf (destination F)(v 12)(lam a body))) by (eapply ArithmeticFactTransport.transport;[|get D];eqs).
 pose proof (ArithmeticFusedSpineOrigin.classifier _ _ _ _ _ _ _ mq ty no) as shape.
 unfold tails;eapply (ArithmeticBoundedBlockMapping.map_block 1 V);[|exact shape].
 apply and_intro;[apply here|].
 match goal with |-derives (?A0::?ctx) _=>pose (g:=fun i=>1+i);pose (K:=A0::ctx);pose (mv:=ArithmeticFusedZeroFrameWitnesses.raised 1 V G A0);pose proof (here ctx A0) as eq end.
 pose proof (mv _ D) as dd;rewrite data_ren in dd.
 pose proof (mv _ L) as ll;cbn [rename_formula] in ll;rewrite ArithmeticBinaryConstructors.binary_rename in ll.
 pose proof (f_equal terminal (layout_ren O S w g)) as te;change (rename_parameters g (terminal F)=terminal (layout (rename_parameters g O)(rename_parameters g S)(act g w))) in te.
 pose proof (f_equal destination (layout_ren O S w g)) as de;change (rename_parameters g (destination F)=destination (layout (rename_parameters g O)(rename_parameters g S)(act g w))) in de.
 change (derives K (origin (rename_parameters g O)(rename_parameters g (destination F))(rn g k)(rn g C)(rn g (v 12))(rn g (v 13))(rn g t)(rn g T)(rn g j)(rn g a)(Var 0))).
 rewrite de. change (derives K (data (rename_parameters g O)(rename_parameters g (terminal F))(rename_parameters g (destination F))(rn g k)(rn g C)(rn g (v 12))(rn g (v 13))(rn g (v 14))(rn g t)(rn g T)(rn g c)(rn g j)(rn g x)(rn g V))) in dd.
 rewrite te,de in dd.
 pose (H0:=layout (rename_parameters g O)(rename_parameters g S)(act g w)).
 assert (rf:derives K (replaced (terminal H0) Zero (rn g (v 12))(rn g (v 14))(rn g t)(rn g x))) by (get dd).
 assert (rv:derives K (replaced (terminal H0) Zero (rn g (v 12))(rn g (v 14))(rn g T)(rn g V))) by (get dd).
 eapply (ArithmeticFusedReturnedSpine.follow K (rename_parameters g O)(rename_parameters g S)(act g w)(act g v)(rn g k)(rn g C)(rn g t)(rn g T)(rn g c)(rn g j)(rn g a)(rn g body)(rn g a)(Var 0));
 [exact (ArithmeticFusedReturnedOrigin.transfer _ _ _ mv _ _ _ _ _ _ H)|get dd|get dd|get dd|get dd| |].
 - eapply ArithmeticFactTransport.transport;[|exact rf];eqs.
 - eapply ArithmeticFactTransport.transport;[|exact rv];eqs.
Qed.
Theorem offers G O S w v k C t T c j x V (F:=layout O S w) (H:ArithmeticFusedReturnedOrigin.frame G O S w v k C)
 (D:derives G (data O (terminal F)(destination F) k C (v 12)(v 13)(v 14) t T c j x V)):
 derives G (accepts O (destination F) k C (v 12)(v 13) t T j x V).
Proof.
 apply ArithmeticBoundedQuantifierBlocks.introduce,imp_intro.
 match goal with |-derives (?A0::?ctx) _=>pose (g:=fun i=>2+i);pose (K:=A0::ctx);pose (mv:=ArithmeticFusedZeroFrameWitnesses.raised 2 x G A0) end.
 pose proof (mv _ D) as dd;rewrite data_ren in dd.
 pose proof (f_equal terminal (layout_ren O S w g)) as te;change (rename_parameters g (terminal F)=terminal (layout (rename_parameters g O)(rename_parameters g S)(act g w))) in te.
 pose proof (f_equal destination (layout_ren O S w g)) as de;change (rename_parameters g (destination F)=destination (layout (rename_parameters g O)(rename_parameters g S)(act g w))) in de.
 change (derives K (tails (rename_parameters g O)(rename_parameters g (destination F))(rn g k)(rn g C)(rn g (v 12))(rn g (v 13))(rn g t)(rn g T)(rn g j)(rn g V)(Var 1))).
 rewrite de;change (derives K (data (rename_parameters g O)(rename_parameters g (terminal F))(rename_parameters g (destination F))(rn g k)(rn g C)(rn g (v 12))(rn g (v 13))(rn g (v 14))(rn g t)(rn g T)(rn g c)(rn g j)(rn g x)(rn g V))) in dd.
 rewrite te,de in dd. eapply (reply K (rename_parameters g O)(rename_parameters g S)(act g w)(act g v)(rn g k)(rn g C)(rn g t)(rn g T)(rn g c)(rn g j)(rn g x)(rn g V)(Var 1)(Var 0));
 [exact (ArithmeticFusedReturnedOrigin.transfer _ _ _ mv _ _ _ _ _ _ H)|exact dd|apply here].
Qed.
End ArithmeticFusedFlatOrigin.
Print Assumptions ArithmeticFusedFlatOrigin.offers.
