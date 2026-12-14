(** Close the comparison and allocate the copy at a second named firing
    when its callee is the original marked lambda supplied as the preceding
    argument. The next body application's selected variable and both grades
    are recovered from its original declaration. *)
From Stdlib Require Import Lists.List.
From PTSrk.SelfConsistency Require Import StructuralCodes ElementaryArithmeticSyntax ElementaryArithmetic ArithmeticEquality
 ArithmeticLogicalDeductions ArithmeticCheckerProgram ArithmeticArgumentPruning ArithmeticBinaryConstructors ArithmeticCallSyntax ArithmeticFactTransport
 ArithmeticRankedRedexProgram ArithmeticRankedOccurrenceInduction ArithmeticSelectedStampWitness ArithmeticSelectedStampLeaves ArithmeticRankStampWitness
 ArithmeticLambdaCallOrigin ArithmeticFreshProductGrades ArithmeticFusedSymbolicOriginalCoordinates ArithmeticFusedSymbolicSelectedSite
 ArithmeticFusedOccurrenceCopyNext ArithmeticFusedOccurrenceCopySelected ArithmeticFusedOccurrenceCopyApplication
 ArithmeticApplicationOccurrenceReturn ArithmeticOccurrenceRouteLive ArithmeticOccurrenceCopyDescent ArithmeticOccurrenceRouteSteps
 ArithmeticOriginalApplicationOccurrences ArithmeticSharedApplicationReturn ArithmeticFusedSymbolicInnerApplication
 ArithmeticLiftedPassInvariant ArithmeticLiftedPassEdges ArithmeticUniformSweepProvenance ArithmeticUniformSweepBetaSource
 ArithmeticUniformSweepBeta ArithmeticUniformSweepSite ArithmeticOffsetSubstitutionSetup ArithmeticTypedEnvironmentSyntax
 ArithmeticRetainedRouteOperations ArithmeticSuperdevelopmentSubstitutionInduction ArithmeticSourceModelWitnesses.
Module ArithmeticFusedOccurrenceCopyNested.
Import ListNotations StructuralCodes ElementaryArithmeticSyntax.ElementaryArithmeticSyntax ElementaryArithmetic.ElementaryArithmetic
 ArithmeticEquality.ArithmeticEquality ArithmeticLogicalDeductions.ArithmeticLogicalDeductions ArithmeticCheckerProgram.ArithmeticCheckerProgram
 ArithmeticSelectedStampWitness.ArithmeticSelectedStampWitness.
Local Abbreviation fs:=(nat->term). Local Abbreviation rn:=rename_term.
Local Abbreviation rs:=ArithmeticSuperdevelopmentSubstitutionInduction.ren. Local Abbreviation ext:=ArithmeticSourceModelWitnesses.extends.
Local Abbreviation app:=(binary TApp). Local Abbreviation lam:=(binary TLam). Local Abbreviation var:=(unary TVar).
Local Abbreviation pi:=(binary TPi). Local Abbreviation env:=(binary GExtend). Local Abbreviation label:=ArithmeticRankedRedexProgram.app_stamp.
Local Abbreviation bind:=ArithmeticRankedRedexProgram.binder_stamp. Local Abbreviation op:=ArithmeticRankedRedexProgram.Application.
Local Abbreviation body_mark:=ArithmeticFusedOccurrenceCopyApplication.body_mark. Local Abbreviation word:=ArithmeticFusedOccurrenceCopyApplication.site_word.
Local Abbreviation orig:=ArithmeticOriginalApplicationOccurrences.origin. Local Abbreviation ready:=ArithmeticSelectedStampLeaves.ready.
Local Abbreviation origin:=ArithmeticLambdaCallOrigin.origin. Local Abbreviation ctx:=ArithmeticFreshProductGrades.ctx.
Local Abbreviation shared:=ArithmeticSharedApplicationReturn.shared. Local Abbreviation carrier:=ArithmeticRankStampWitness.carrier.
Local Abbreviation box:=ArithmeticOccurrenceRouteSteps.copy_tables. Local Abbreviation models:=ArithmeticOccurrenceCopyDescent.models.
Local Abbreviation move:=ArithmeticOccurrenceCopyDescent.move. Local Abbreviation site:=ArithmeticUniformSweepSite.site.
Local Abbreviation deco:=ArithmeticLiftedPassInvariant.decorate. Local Abbreviation edges:=ArithmeticUniformSweepProvenance.call_edges.
Local Abbreviation call:=ArithmeticUniformSweepProvenance.call. Local Abbreviation frame:=ArithmeticUniformSweepBetaSource.frame.
Local Abbreviation body:=ArithmeticFusedOccurrenceCopySelected.body. Local Abbreviation align:=ArithmeticUniformSweepBetaSource.align.
Local Abbreviation ret:=ArithmeticApplicationOccurrenceReturn.returned. Local Abbreviation post:=ArithmeticUniformSweepBeta.post.
Local Ltac field H:=first [exact H|exact (and_left _ _ _ H)|let u:=constr:(and_right _ _ _ H) in field u].
Lemma body_ren X fp z n D ann t C j tag flag prev a lab f:
 rename_formula f (body X fp z n D ann t C j tag flag prev a lab)=
 body (ren f X)(rs f fp)(rn f z)(rn f n)(rn f D)(rn f ann)(rn f t)(rn f C)(rn f j)(rn f tag)(rn f flag)(rs f prev)(rs f a)(rn f lab).
Proof.
 unfold body;cbn [rename_formula];rewrite ArithmeticTypedEnvironmentSyntax.typing_rename,!ArithmeticBinaryConstructors.binary_rename,
 payload_ren,ArithmeticOccurrenceCopyDescent.move_ren,ArithmeticOccurrenceRouteLive.live_ren,ArithmeticRetainedRouteOperations.append_ren;reflexivity.
Qed.

Section Firing.
Context (G:list formula)(X:settings)(p q fp ap prev a o s r:fs)(z H d:term)(init:fs)(pred:ArithmeticRankedOccurrenceInduction.motive)(old:bool)(P:ArithmeticOffsetSubstitutionSetup.parameters)
 (c x C j oldlabel u U V l h tag flag:term).
Context (M:derives G (ready X))(space:derives G (shared p fp init z (carrier(obs X)) H))
 (source:derives G (orig X (Succ(ap 0))(ctx ap)(var c)x C o))
 (outer:derives G (body X fp z (ap 0)(ap 1)(pi (ap 2)(ap 3))(app(var c)x)C j (body_mark o) Zero prev a oldlabel))
 (origin0:derives G (origin X ap u U V l h tag flag))
 (operand:derives G (Eq (a 6)(lam(ap 2)u)))(operand_stamp:derives G (Eq (a 7)(bind(ap 5)(ap 7)l tag)))
 (raw:derives G (Eq (a 9)(app(s 2)(s 3))))(stamp:derives G (Eq oldlabel(label(s 10)(s 4)(s 5))))
 (S:site G (deco pred) p q d (op old) s (r 9))(children:derives G (call (deco pred) p d old s r))
 (F:frame G p old s d r P).
Definition compare:derives G (align s r).
Proof.
 assert (cm:derives G (models(box fp))) by (pose (inc:=and_left _ _ _ (and_right _ _ _ (and_right _ _ _ space)));eapply and_left;eapply and_right;exact inc).
 pose (cp:=ArithmeticFusedOccurrenceCopyNext.at_input G fp (a 6)(a 7)(var c)x o (a 9)oldlabel s ltac:(field outer) raw stamp).
 assert (input:derives G (move (box fp) Zero (lam(ap 2)u)(bind(ap 5)(ap 7)l tag)
  (app(var c)x)(body_mark o)(app(s 2)(s 3))(label(s 10)(s 4)(s 5)))).
 { apply and_intro;[eapply ArithmeticFactTransport.transport;[|eapply and_left;exact cp]|eapply ArithmeticFactTransport.transport;[|eapply and_right;exact cp]];
   repeat first [split|exact tt|apply eq_reflexivity|exact operand|exact operand_stamp]. }
 pose (at_depth:=ArithmeticFusedSymbolicOriginalCoordinates.depth G X (Succ(ap 0))(Add(Succ(ap 0))Zero)(ctx ap)(var c)x C o
 (symmetry _ _ _ (arithmetic _ _ (addition_zero _))) source).
 eapply (ArithmeticFusedSymbolicSelectedSite.direct G X ap p q s r (box fp) o Zero (ctx ap) c x C u U V l h tag flag d old pred P);
 [exact M|exact cm|exact origin0|do 3 eapply and_right;eapply and_left;exact origin0|exact at_depth|exact S|exact children|exact F|exact input].
Qed.
Theorem advance Z (clock:derives G (Le (Succ(Succ Zero)) H))(depth:derives G (Eq (prev 1)(s 1)))
 (edge:derives G (edges q old s r))
 (go:forall K f new flag',ext G K f->derives K (post (rs f p)(rs f s)(rs f r)(rn f d)new flag')->
 derives K (ret (ren f X)(rs f fp)(rn f z)(Succ Zero)(word (rn f z)(rn f(a 6))(rn f(a 7)))(Succ(rn f(ap 0)))
  (env(rn f(ap 1))(pi(rn f(ap 2))(rn f(ap 3))))(var(rn f c))(rn f x)(rn f C)(rs f o)(rs f s)(rs f r)new)->
 derives K (rename_formula f Z)):derives G Z.
Proof.
 eapply (ArithmeticUniformSweepBeta.advance G p old s d r P Z F compare);intros K f cc new flag' mv certificate step.
 rewrite (ArithmeticLiftedPassEdges.cert_ext _ _ _ _ _ (ArithmeticUniformSweepBeta.worker_ren p s r d f)) in certificate.
 pose proof (mv _ space) as space1;rewrite (ArithmeticFusedSymbolicInnerApplication.shared_ren X) in space1.
 pose proof (mv _ source) as src1;rewrite ArithmeticOriginalApplicationOccurrences.origin_ren,ArithmeticArgumentPruning.unary_rename in src1.
 unfold ctx,ArithmeticFreshProductGrades.decl in src1;rewrite !ArithmeticBinaryConstructors.binary_rename in src1.
 pose proof (mv _ outer) as out1;rewrite body_ren,!ArithmeticBinaryConstructors.binary_rename,ArithmeticArgumentPruning.unary_rename,ArithmeticFusedOccurrenceCopyApplication.body_mark_ren in out1.
 pose proof (mv _ raw) as eq1;cbn [rename_formula] in eq1;rewrite ArithmeticBinaryConstructors.binary_rename in eq1.
 pose proof (mv _ stamp) as st1;cbn [rename_formula] in st1;unfold label in st1;rewrite !ArithmeticCallSyntax.pair_rename in st1.
 pose proof (mv _ children) as kids;rewrite ArithmeticLiftedPassEdges.call_ren in kids.
 pose proof (mv _ edge) as ed;rewrite ArithmeticLiftedPassEdges.call_edges_ren in ed.
 apply (go K f new flag' mv step).
 eapply (ArithmeticFusedOccurrenceCopyNext.return_again K (ren f X)(rs f p)(rs f q)(rs f fp)(rs f init)(rn f z)(rn f H)
 (rn f(ap 0))(rn f(ap 1))(pi(rn f(ap 2))(rn f(ap 3)))(var(rn f c))(rn f x)(rn f C)(rs f o)(rn f j)
 (rs f prev)(rs f a)(rn f oldlabel) pred (rn f d)old (rs f s)(rs f r)(ArithmeticOffsetSubstitutionSetup.rename_parameters f P) cc new flag');
 [exact space1|exact (mv _ clock)|exact src1|exact out1|exact (mv _ depth)|exact eq1|exact st1|eapply ArithmeticUniformSweepSite.lift;[exact mv|exact S]|
 exact ed|exact kids|eapply ArithmeticUniformSweepBeta.lift;[exact mv|exact F]|exact certificate|exact step].
Qed.
End Firing.
End ArithmeticFusedOccurrenceCopyNested.
Print Assumptions ArithmeticFusedOccurrenceCopyNested.advance.
