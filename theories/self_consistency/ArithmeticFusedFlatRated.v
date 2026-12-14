(** A continued rank-one stage reads its actual grade from the previous
    original product formation. Both the grade and the eventual worker
    answers are bounded witnesses in the same arithmetic derivation. *)
From Stdlib Require Import Lists.List Lia.
From PTSrk.SelfConsistency Require Import StructuralCodes ElementaryArithmeticSyntax ElementaryArithmetic ArithmeticLogicalDeductions ArithmeticOrderDeductions
 ArithmeticCheckerProgram ArithmeticCheckerFacts ArithmeticHereditaryNormalSetup ArithmeticTypedEnvironmentSyntax ArithmeticTypedReplacementSyntax
 ArithmeticFormulaActions ArithmeticQuantifierBlocks ArithmeticClauseFormula ArithmeticBoundedQuantifierBlocks ArithmeticBoundedBlockMapping ArithmeticBoundedClauseSyntax ArithmeticBinaryConstructors
 ArithmeticFusedFlatGrades ArithmeticFusedFlatPair ArithmeticFusedFlatFuture ArithmeticFusedFlatHistory ArithmeticFusedFlatOrigin ArithmeticFusedFlatCall ArithmeticFusedFlatNext
 ArithmeticFusedSpineOrigin ArithmeticFusedSpineContinue ArithmeticFusedSpineReplay ArithmeticFusedReturnedOrigin ArithmeticFusedZeroFrameSyntax ArithmeticFusedZeroFrameActions
 ArithmeticFusedZeroFrameProvider ArithmeticFusedZeroFrameWitnesses.
Module ArithmeticFusedFlatRated.
Import ListNotations StructuralCodes ElementaryArithmeticSyntax.ElementaryArithmeticSyntax ElementaryArithmetic.ElementaryArithmetic ArithmeticLogicalDeductions.ArithmeticLogicalDeductions
 ArithmeticOrderDeductions.ArithmeticOrderDeductions ArithmeticCheckerProgram.ArithmeticCheckerProgram ArithmeticClauseFormula.ArithmeticClauseFormula
 ArithmeticQuantifierBlocks.ArithmeticQuantifierBlocks ArithmeticBoundedQuantifierBlocks.ArithmeticBoundedQuantifierBlocks ArithmeticHereditaryNormalSetup.ArithmeticHereditaryNormalSetup ArithmeticTypedEnvironmentSyntax.ArithmeticTypedEnvironmentSyntax
 ArithmeticFusedZeroFrameSyntax.ArithmeticFusedZeroFrameSyntax ArithmeticFusedZeroFrameProvider.ArithmeticFusedZeroFrameProvider.
Local Abbreviation ext:=(binary GExtend).
Local Abbreviation pi:=(binary TPi).
Local Abbreviation mvf:=ArithmeticFusedFlatPair.move.
Local Abbreviation ans:=ArithmeticFusedFlatFuture.answer.
Local Abbreviation flat:=ArithmeticFusedFlatFuture.out.
Local Abbreviation call:=ArithmeticFusedFlatCall.cover.
Local Abbreviation room:=ArithmeticFusedSpineReplay.resources.
Local Abbreviation basehist:=ArithmeticFusedFlatHistory.base.
Local Abbreviation visible:=ArithmeticFusedFlatHistory.visible.
Local Abbreviation done:=ArithmeticFusedFlatHistory.outcome.
Local Abbreviation actual:=ArithmeticFusedFlatGrades.actual.
Local Abbreviation grd:=ArithmeticFusedFlatGrades.result.
Local Abbreviation src:=ArithmeticFusedFlatCall.source.
Local Abbreviation rn:=rename_term.
Local Ltac get H:=first [exact H|exact (and_left _ _ _ H)|let T:=constr:(and_right _ _ _ H) in get T].
Lemma ans_ren F N f x V g:rename_formula g (ans F N f x V)=ans (rename_family g F)(rename_parameters g N)(mvf g f)(rn g x)(rn g V).
Proof. unfold ans;cbn [rename_formula];rewrite ArithmeticTypedReplacementSyntax.point_rename,ArithmeticFusedFlatPair.sequential_ren,ArithmeticBinaryConstructors.binary_rename;reflexivity. Qed.
Lemma flat_ren F N f g:rename_formula g (flat F N f)=flat (rename_family g F)(rename_parameters g N)(mvf g f).
Proof. unfold flat;rewrite ArithmeticBoundedClauseSyntax.block_rename,ans_ren,ArithmeticFusedZeroFrameActions.width_ren,up_ren,up_parameters_rename.
 f_equal. unfold ans,ArithmeticFusedFlatPair.sequential,mvf.
 repeat change (rn (fun i=>2+i) ?t) with (up 2 t). rewrite !ArithmeticBoundedClauseSyntax.up_rename;reflexivity.
Qed.
Definition classified G O Q k C n D A B X Z r (R:derives G (grd O Q k C n D A B X Z r)):derives G (ArithmeticTypedEnvironmentSyntax.classified Q Zero n D X).
Proof. eapply (eliminate 2 (syntax_bound O));[|exact R];unfold raise;rewrite classified_rename;eapply and_left;apply here. Qed.
Definition result O K F N (f:nat->term) ann r:=exists_block 2 (syntax_bound O)
 (And (Le (Var 0)(up 2 r)) (done (up_parameters 2 O)(up_parameters 2 K)(up_family 2 F)(up_parameters 2 N)(mvf (fun i=>2+i) f)(up 2 ann)(Var 0))).
Theorem apply_at G O S ww v K Q N f m C A Z r ann (F:=layout O S ww)
 (fr:ArithmeticFusedReturnedOrigin.frame G O S ww v (Succ(f 0))(f 1))
 (d0:f 1=ext C A) (d1:v 12=f 2) (d2:v 13=f 3) (d3:v 14=ext (f 4)(f 6))
 (R:derives G (grd O Q (f 0) C (f 2)(f 3) A (f 11) ann Z r))
 (base0:derives G (basehist O K m f))
 (res:derives G (room O K (terminal F)(visible O m)))
 (cost:derives G (call (destination F) N (width F) f ann))
 (out:derives G (flat F N f)):derives G (result O K F N f ann r).
Proof.
 unfold result;eapply (ArithmeticBoundedBlockMapping.map_block 2 (syntax_bound O));[|exact R].
 match goal with |-derives (?A0::?ctx) _=>pose (g:=fun i=>2+i);pose (L:=A0::ctx);pose (mv:=ArithmeticFusedZeroFrameWitnesses.raised 2 (syntax_bound O) G A0);pose proof (here ctx A0) as w end.
 change (derives L (And (Le (Var 0)(rn g r)) (done (rename_parameters g O)(rename_parameters g K)(rename_family g F)(rename_parameters g N)(mvf g f)(rn g ann)(Var 0)))).
 change (derives L (actual (rename_parameters g O)(rename_parameters g Q)(rn g (f 0))(rn g C)(rn g (f 2))(rn g (f 3))(rn g A)(rn g (f 11))(rn g ann)(rn g Z)(rn g r)(Var 1)(Var 0))) in w.
 apply and_intro;[get w|].
 pose proof (mv _ base0) as mm;rewrite ArithmeticFusedFlatHistory.base_ren in mm.
 pose proof (mv _ res) as rr;rewrite ArithmeticFusedSpineContinue.replay_ren in rr.
 pose proof (mv _ cost) as cc;rewrite ArithmeticFusedFlatCall.cover_ren,ArithmeticFusedZeroFrameActions.width_ren in cc.
 pose proof (mv _ out) as oo;rewrite flat_ren in oo.
 pose proof (layout_ren O S ww g) as lay;fold F in lay.
 eapply (ArithmeticFusedFlatHistory.attach L (rename_parameters g O)(rename_parameters g K)(rename_family g F)(rename_parameters g N)(rn g m)(mvf g f)(rn g ann)(Var 0));[exact mm|exact rr|].
 rewrite lay. eapply (ArithmeticFusedFlatCall.complete L (rename_parameters g O)(rename_parameters g S)(mvf g ww)(mvf g v)(rename_parameters g N)(mvf g f)(rn g ann)(Var 1)(Var 0)).
 - exact (ArithmeticFusedReturnedOrigin.transfer _ _ _ mv _ _ _ _ _ _ fr).
 - exact (f_equal (rn g) d1).
 - exact (f_equal (rn g) d2).
 - unfold mvf;rewrite d3,ArithmeticBinaryConstructors.binary_rename;reflexivity.
 - unfold src;apply and_intro;[get mm|apply and_intro;[get mm|apply and_intro;[|get w]]].
   change (derives L (typing (rename_parameters g O)(Succ(rn g (f 0)))(rn g (f 1))(rn g (f 11))(unary TSort (Var 1))));rewrite d0,ArithmeticBinaryConstructors.binary_rename;get w.
 - change (derives L (call (destination (layout (rename_parameters g O)(rename_parameters g S)(mvf g ww)))(rename_parameters g N)(width (layout (rename_parameters g O)(rename_parameters g S)(mvf g ww)))(mvf g f)(rn g ann))).
   unfold mvf;rewrite <-lay;exact cc.
 - unfold mvf;rewrite <-lay;exact oo.
Qed.
End ArithmeticFusedFlatRated.
Print Assumptions ArithmeticFusedFlatRated.apply_at.
