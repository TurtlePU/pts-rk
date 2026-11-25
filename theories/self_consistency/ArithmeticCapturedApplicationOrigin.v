(** Keep the selected contraction and its three usable scopes while choosing
    the original dependent function type and projecting its normalized product. *)
From Stdlib Require Import Lists.List Lia.
From PTSrk.SelfConsistency Require Import StructuralCodes ElementaryArithmeticSyntax ElementaryArithmetic ArithmeticEquality ArithmeticLogicalDeductions
 ArithmeticCheckerProgram ArithmeticCheckerFacts ArithmeticHereditaryNormalSetup ArithmeticSourceModelWitnesses ArithmeticSourceStageSelection ArithmeticSourceLocations ArithmeticSourceBetaLeafCases
 ArithmeticSourcePremiseInduction ArithmeticNeutralSourceOrigin ArithmeticNeutralLiteralProduct ArithmeticNormalizedApplicationOrigin ArithmeticTermTowerBounds ArithmeticParallelPassModels ArithmeticParallelPassObservation ArithmeticParallelPassBounds
 ArithmeticNeutralProjectionBudget ArithmeticNeutralProductHistory ArithmeticProductResidualHistories ArithmeticApplicationResidualCases ArithmeticParallelPassViewSyntax ArithmeticLambdaWorkerProfile
 ArithmeticTypedSourceParallelContractum ArithmeticSelectedSourceHistories ArithmeticProjectedRawInput ArithmeticBinaryConstructors ArithmeticDomainSyntax.
Module ArithmeticCapturedApplicationOrigin.
Import ListNotations StructuralCodes ElementaryArithmeticSyntax.ElementaryArithmeticSyntax ElementaryArithmetic.ElementaryArithmetic ArithmeticEquality.ArithmeticEquality ArithmeticLogicalDeductions.ArithmeticLogicalDeductions
 ArithmeticCheckerProgram.ArithmeticCheckerProgram ArithmeticCheckerFacts.ArithmeticCheckerFacts ArithmeticHereditaryNormalSetup.ArithmeticHereditaryNormalSetup ArithmeticSourceLocations.ArithmeticSourceLocations.
Local Abbreviation rn:=rename_term.
Local Abbreviation act:=ArithmeticParallelPassObservation.ren.
Local Abbreviation it:=ArithmeticTermTowerBounds.iterate.
Local Abbreviation ext:=ArithmeticSourceModelWitnesses.extends.
Local Abbreviation obs:=ArithmeticSourceBetaLeafCases.observations.
Local Abbreviation app:=(binary TApp).
Local Abbreviation xt:=(binary GExtend).
Local Abbreviation parts:=ArithmeticNormalizedApplicationOrigin.parts.
Local Abbreviation ready:=ArithmeticParallelPassBounds.ready.
Local Abbreviation frm:=ArithmeticParallelPassObservation.frame.
Local Abbreviation br:=ArithmeticProductResidualHistories.branches.
Local Abbreviation win:=ArithmeticNeutralProjectionBudget.window.
Local Abbreviation wt0:=ArithmeticNeutralProductHistory.raw.
Local Abbreviation sc:=ArithmeticProjectedRawInput.scoped.
Local Abbreviation cap:=ArithmeticApplicationResidualCases.capture.
Local Abbreviation shr:=ArithmeticTypedSourceParallelContractum.shared.
Local Opaque ArithmeticTermTowerBounds.iterate.
Local Ltac get H:=first [exact H|exact (and_left _ _ _ H)|let a:=constr:(and_right _ _ _ H) in get a].
Local Ltac carry m H law:=let z:=fresh in pose proof (m _ H) as z;rewrite law in z;exact z.
Local Abbreviation join:=ArithmeticSourceStageSelection.compose.
Lemma shared_at g v p i:rn g (shr v p i)=shr (rn g v)(act g p) i.
Proof. destruct i as [|[|[|[|[|[|[|[|i]]]]]]]];unfold shr;cbn [nth].
 - apply ArithmeticParallelPassBounds.runs_rename.
 - reflexivity.
 - apply ArithmeticParallelPassBounds.raw_rename.
 - reflexivity.
 - apply ArithmeticParallelPassBounds.forms_rename.
 - reflexivity.
 - reflexivity.
 - cbn [rename_term];rewrite ArithmeticParallelPassBounds.scopes_rename;reflexivity.
 - destruct i;reflexivity. Qed.
Lemma reconvert g v p q n r u F V k z f a:
 cap (act g (shr v p))(act g (shr v q))(act g (shr v q)) n r u F V k z f a=cap (shr (rn g v)(act g p))(shr (rn g v)(act g q))(shr (rn g v)(act g q)) n r u F V k z f a.
Proof. unfold cap,ArithmeticParallelPassViewSyntax.beta,ArithmeticParallelPassViewSyntax.beta_body,ArithmeticParallelPassViewSyntax.contracted,ArithmeticParallelPassViewSyntax.radius,act;repeat rewrite shared_at;reflexivity. Qed.
Lemma cap_ren g v p q n r u F V k z f a:rename_formula g (cap (shr v p)(shr v q)(shr v q) n r u F V k z f a)=
 cap (shr (rn g v)(act g p))(shr (rn g v)(act g q))(shr (rn g v)(act g q))(rn g n)(rn g r)(rn g u)(rn g F)(rn g V)(rn g k)(rn g z)(rn g f)(rn g a).
Proof. rewrite <-(reconvert g v p q);unfold cap;cbn [rename_formula];rewrite ArithmeticParallelPassViewSyntax.beta_rename,!ArithmeticLambdaWorkerProfile.prefix_rename;reflexivity. Qed.
Record history G v p q n r u F V k z f a:=History {
 function_scope:sc G n f;operand_scope:sc G n a;result_scope:sc G n z;
 contracted:derives G (cap (shr v p)(shr v q)(shr v q) n r u F V k z f a)}.
Definition history_up G v p q n r u F V k z f a J g (m:ext G J g)(H:history G v p q n r u F V k z f a):
 history J (rn g v)(act g p)(act g q)(rn g n)(rn g r)(rn g u)(rn g F)(rn g V)(rn g k)(rn g z)(rn g f)(rn g a).
Proof. destruct H;constructor;first [eapply ArithmeticProjectedRawInput.scoped_up;[exact m|assumption]|carry m contracted0 cap_ren]. Qed.
Definition selected w n D decl outer f a x r g v J h R q lift ar br0 aa bb L H prod A B ca av cb bv s dc du:=
 ((derives J (parts (at_model (moved h w))(Succ(rn h n))(xt (rn h D)(rn h decl))(rn h f)(rn h a)(rn h outer) A B ca av cb bv s dc du))*
 (derives J (Eq cb (rn h g)))*
 (derives J (model (wt0 (moved h w)) R (Succ(wt0 (moved h w)))))*
 (derives J (frm q))*(derives J (win q (rn h v) ar br0 (rn h r)))*
 (sc J (Succ(rn h n)) br0)*(derives J (Le prod (it 48 (rn h v))))*
 (derives J (br (wt0(moved h w)) R q (rn h n) Zero (rn h x) A B prod (rn h r) lift ar br0 aa bb L H)))%type.
Lemma moved_comp f g w:moved g (moved f w)=moved (fun j=>g(f j)) w.
Proof. destruct w;unfold moved;cbn [index digit seed raw normal worker entry];f_equal;apply ArithmeticEquality.rename_term_comp. Qed.
Local Ltac compress H:=unfold ArithmeticSourcePremiseInduction.acted,act in H;repeat first [rewrite moved_comp in H|rewrite ArithmeticEquality.rename_term_comp in H].
Theorem original G e a b c r d i k w p wa wc wt wx v q j h u z f x X
 (O:obs G e a b c r d i k w p wa wc wt wx v q j h u z)(E:derives G (Eq (wt 7)(app f x)))
 (use:forall J g R q1 lift ar br0 aa bb L H prod A B ca av cb bv t dc du,ext G J g->
 selected w (p 2)(p 3)(wa 7)(wc 7) f x (wx 7)(p 12)(p 13) v J g R q1 lift ar br0 aa bb L H prod A B ca av cb bv t dc du->derives J (rename_formula g X)):derives G X.
Proof.
 eapply (ArithmeticNeutralSourceOrigin.original G e a b c r d i k w p wa wc wt wx v q j h u z f x X O E).
 intros J g A B ca av cb bv t dc du m src grade.
 pose proof (ArithmeticSourceBetaLeafCases.lift _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ m O) as o0.
 eapply (ArithmeticParallelPassModels.all_tables J (it 48 (rn g v)));intros K l pp ml _ funded;rewrite ArithmeticDomainSyntax.rename_formula_comp.
 pose proof (ArithmeticSourceBetaLeafCases.lift _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ ml o0) as o1.
 pose proof (ml _ src) as src1;rewrite ArithmeticNormalizedApplicationOrigin.parts_ren,at_model_rename,ArithmeticBinaryConstructors.binary_rename in src1.
 pose proof (ml _ grade) as grade1;rewrite ArithmeticTermTowerBounds.iterate_rename in funded.
 eapply (ArithmeticNeutralLiteralProduct.at_models K _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ pp (rn l(rn g f))(rn l A)(rn l B));[exact o1|exact funded|get src1|].
 intros L0 m0 R q1 lift ar br0 aa bb L H prod mh raw0 frame budget scope sz branches;rewrite ArithmeticDomainSyntax.rename_formula_comp.
 pose (gl:=fun ii=>l(g ii));pose (f0:=fun ii=>m0(l(g ii))).
 pose proof (mh _ src1) as src2;rewrite ArithmeticNormalizedApplicationOrigin.parts_ren,at_model_rename,ArithmeticBinaryConstructors.binary_rename in src2.
 pose proof (mh _ grade1) as gr2;cbn [rename_formula] in gr2.
 eapply (use L0 f0 R q1 lift ar br0 aa bb L H prod (rn m0(rn l A))(rn m0(rn l B))(rn m0(rn l ca))(rn m0(rn l av))(rn m0(rn l cb))(rn m0(rn l bv))(rn m0(rn l t))(rn m0(rn l dc))(rn m0(rn l du)) (join _ _ _ _ _ (join _ _ _ _ _ m ml) mh)).
 unfold selected,f0;repeat apply pair;try first [exact frame|solve [compress raw0;exact raw0]|solve [compress branches;exact branches]|solve [compress budget;exact budget]|solve [compress scope;exact scope]|solve [compress sz;exact sz]|solve [compress gr2;rewrite !ArithmeticEquality.rename_term_comp;exact gr2]|solve [compress src2;rewrite !ArithmeticEquality.rename_term_comp;exact src2]].
 - cbn [rename_term] in src2;compress src2;repeat rewrite ArithmeticEquality.rename_term_comp;exact src2.
 - compress branches;repeat rewrite ArithmeticEquality.rename_term_comp;exact branches.
Qed.
End ArithmeticCapturedApplicationOrigin.
Print Assumptions ArithmeticCapturedApplicationOrigin.original.
