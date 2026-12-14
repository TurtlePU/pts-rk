(** A newly exposed lambda is the result of a particular beta call. Keep
    the source application, both evaluated operands, and its place in the
    original history together, so its remaining sweep count is available. *)
From Stdlib Require Import Lists.List.
From PTSrk.SelfConsistency Require Import StructuralCodes ElementaryArithmeticSyntax ElementaryArithmetic ArithmeticEquality ArithmeticLogicalDeductions
 ArithmeticFormulaActions ArithmeticDomainSyntax ArithmeticBoundedDigits ArithmeticBoundedDigitSubstitution ArithmeticCheckerProgram ArithmeticBinaryConstructors ArithmeticTypedEnvironmentSyntax
 ArithmeticRankedOccurrenceInduction ArithmeticParallelPassObservation ArithmeticParallelPassViewSyntax ArithmeticParallelPassUniquenessSyntax
 ArithmeticNormalHistorySyntax ArithmeticLambdaWorkerProfile ArithmeticFusedZeroFrameWitnesses ArithmeticGuardedLambdaExposure ArithmeticGuardedLambdaPredecessor.
Module ArithmeticGuardedHistoryBirth.
Import ListNotations StructuralCodes ElementaryArithmeticSyntax.ElementaryArithmeticSyntax ElementaryArithmetic.ElementaryArithmetic
 ArithmeticEquality.ArithmeticEquality ArithmeticLogicalDeductions.ArithmeticLogicalDeductions ArithmeticCheckerProgram.ArithmeticCheckerProgram
 ArithmeticBinaryConstructors.ArithmeticBinaryConstructors ArithmeticParallelPassObservation.ArithmeticParallelPassObservation.
Local Abbreviation rn:=rename_term. Local Abbreviation rf:=rename_formula. Local Abbreviation lam:=ArithmeticTypedEnvironmentSyntax.lambda.
Local Abbreviation mv:=ArithmeticFusedZeroFrameWitnesses.move. Local Abbreviation beta:=ArithmeticParallelPassViewSyntax.beta.
Local Abbreviation hist:=ArithmeticNormalHistorySyntax.history. Local Abbreviation adjacent:=ArithmeticGuardedLambdaExposure.adjacent.
Local Abbreviation join:=ArithmeticRankedOccurrenceInduction.compose.
Definition call p n x y a b F U:=And (Eq x (binary TApp a b)) (And (obs p n a F) (And (obs p n b U)(beta p F U y))).
Lemma adjacent_ren p n L len v k x y g:rf g (adjacent p n L len v k x y)=adjacent (ren g p)(rn g n)(rn g L)(rn g len)(rn g v)(rn g k)(rn g x)(rn g y).
Proof. unfold adjacent,Not;cbn [rf rename_formula];rewrite !ArithmeticBoundedDigitSubstitution.bounded_digit_rename,actual_rename,!ArithmeticTypedEnvironmentSyntax.lambda_rename,ArithmeticLambdaWorkerProfile.prefix_rename;reflexivity. Qed.
Lemma call_ren p n x y a b F U g:rf g (call p n x y a b F U)=call (ren g p)(rn g n)(rn g x)(rn g y)(rn g a)(rn g b)(rn g F)(rn g U).
Proof. unfold call;cbn [rf rename_formula];rewrite binary_rename,!obs_rename,ArithmeticParallelPassViewSyntax.beta_rename;reflexivity. Qed.
Lemma beta_ext p q F U v (same:forall j,p j=q j):beta p F U v=beta q F U v.
Proof. unfold beta,ArithmeticParallelPassViewSyntax.radius,ArithmeticParallelPassViewSyntax.beta_body,ArithmeticParallelPassViewSyntax.contracted,ren.
 rewrite (same 0),(same 4),(same 1),(same 2);reflexivity. Qed.
Definition edge G p n x y Z (m:derives G (frame p))(e:derives G (actual p n x y))(l:derives G (Not(lam x)))(r:derives G (lam y))
 (use:forall J f,mv G J f->forall a b F U,derives J (call (ren f p)(rn f n)(rn f x)(rn f y)a b F U)->derives J (rf f Z)):derives G Z.
Proof.
 eapply (ArithmeticGuardedLambdaPredecessor.source G p n x y Z m (or_right _ _ _ e) l r).
 intros K f w a b eq;pose proof (w _ m) as mm;rewrite frame_rename in mm. pose proof (w _ e) as ee;rewrite actual_rename in ee.
 pose proof (w _ r) as rr;rewrite ArithmeticTypedEnvironmentSyntax.lambda_rename in rr.
 eapply (ArithmeticGuardedLambdaPredecessor.effect_at K (ren f p) (rn f n)(rn f x)(rn f y)a b _ mm (or_right _ _ _ ee) rr eq).
 intros J g w1 F U o1 o2 b0;rewrite ArithmeticDomainSyntax.rename_formula_comp.
 pose (h:=fun i=>g(f i));eapply (use J h (join _ _ _ _ _ w w1) (rn g a)(rn g b) F U).
 unfold call;apply and_intro;[pose proof (w1 _ eq) as q;cbn [rf rename_formula] in q;rewrite binary_rename,rename_term_comp in q;exact q|].
 unfold h;rewrite <-(rename_term_comp n g f),<-(rename_term_comp y g f).
 assert (pr:forall i,ren g (ren f p) i=ren h p i) by (intro i;apply rename_term_comp).
 apply and_intro;[rewrite <-(ArithmeticParallelPassUniquenessSyntax.obs_ext _ _ _ _ _ pr);exact o1|].
 apply and_intro;[rewrite <-(ArithmeticParallelPassUniquenessSyntax.obs_ext _ _ _ _ _ pr);exact o2|].
 rewrite <-(beta_ext _ _ _ _ _ pr);exact b0.
Defined.
Definition history G p n t v len L Z (m:derives G (frame p))(h:derives G (hist (p 0)(p 5)n t v len L))(l:derives G (Not(lam t)))(r:derives G (lam v))
 (use:forall J f,mv G J f->forall k x y a b F U,derives J (adjacent (ren f p)(rn f n)(rn f L)(rn f len)(rn f v)k x y)->
 derives J (call (ren f p)(rn f n)x y a b F U)->derives J (rf f Z)):derives G Z.
Proof.
 eapply (ArithmeticGuardedLambdaExposure.locate G p n t v len L Z h l r).
 intros K f w k x y d;pose proof (w _ m) as mm;rewrite frame_rename in mm.
 pose (ends:=and_right _ _ _ (and_right _ _ _ (and_right _ _ _ d))). pose (sh:=and_right _ _ _ ends).
 eapply (edge K (ren f p)(rn f n)x y _ mm (and_left _ _ _ ends)(and_left _ _ _ sh)(and_left _ _ _ (and_right _ _ _ sh))).
 intros J g w1 a b F U paid;rewrite ArithmeticDomainSyntax.rename_formula_comp.
 pose (j:=fun i=>g(f i));eapply (use J j (join _ _ _ _ _ w w1) (rn g k)(rn g x)(rn g y)a b F U).
 - pose proof (w1 _ d) as dd;rewrite adjacent_ren in dd;unfold adjacent,actual,ren in dd|-*;repeat rewrite rename_term_comp in dd;exact dd.
 - unfold call in *;pose proof (and_left _ _ _ (and_right _ _ _ paid)) as o1;pose proof (and_left _ _ _ (and_right _ _ _ (and_right _ _ _ paid))) as o2.
   assert (pr:forall i,ren g (ren f p) i=ren j p i) by (intro i;apply rename_term_comp).
   apply and_intro;[eapply and_left;exact paid|]. unfold j;rewrite <-(rename_term_comp n g f).
   apply and_intro;[rewrite <-(ArithmeticParallelPassUniquenessSyntax.obs_ext _ _ _ _ _ pr);exact o1|]. apply and_intro;[rewrite <-(ArithmeticParallelPassUniquenessSyntax.obs_ext _ _ _ _ _ pr);exact o2|].
   pose proof (and_right _ _ _ (and_right _ _ _ (and_right _ _ _ paid))) as b0.
   rewrite <-(beta_ext _ _ _ _ _ pr);exact b0.
Defined.
End ArithmeticGuardedHistoryBirth.
Print Assumptions ArithmeticGuardedHistoryBirth.history.
