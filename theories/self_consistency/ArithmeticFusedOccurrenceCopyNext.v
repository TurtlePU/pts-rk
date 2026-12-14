(** The next firing after the original callee's application body was copied.
    Both operands and the next caller grades come from that body's original
    typing. The actual replacement may still reduce during the next sweep. *)
From Stdlib Require Import Lists.List.
From PTSrk.SelfConsistency Require Import StructuralCodes ElementaryArithmeticSyntax ElementaryArithmetic ArithmeticEquality
 ArithmeticLogicalDeductions ArithmeticOrderDeductions ArithmeticCheckerProgram ArithmeticCallSyntax ArithmeticCallCongruence ArithmeticFactTransport ArithmeticBinaryConstructors
 ArithmeticRankedRedexProgram ArithmeticRankedRedexCases ArithmeticSelectedStampWitness ArithmeticSelectedStampLeaves
 ArithmeticOccurrenceCopyDescent ArithmeticOccurrenceRouteSteps ArithmeticOccurrenceVariableAction
 ArithmeticOccurrenceRouteLive ArithmeticRankStampWitness ArithmeticLiftedPassStorage ArithmeticLiftedPassInvariant
 ArithmeticLiftedPassEdges ArithmeticLiftedPassConstructors ArithmeticSharedApplicationReturn ArithmeticApplicationOccurrenceReturn
 ArithmeticApplicationOccurrenceRoutes ArithmeticFirstApplicationReturn ArithmeticUniformSweepBetaSource ArithmeticUniformSweepSite
 ArithmeticUniformSweepProvenance ArithmeticUniformContractumSupply ArithmeticUniformSweepBeta ArithmeticUniformRankedNodes
 ArithmeticFusedOccurrenceCopyApplication ArithmeticFusedOccurrenceCopySelected ArithmeticOriginalApplicationOccurrences
 ArithmeticFusedSymbolicApplicationGrade ArithmeticFusedSymbolicCopyGrade ArithmeticSelectedLambdaComparison
 ArithmeticTypedEnvironmentSyntax ArithmeticCallBounds ArithmeticHereditaryNormalSetup.
Module ArithmeticFusedOccurrenceCopyNext.
Import ListNotations StructuralCodes ElementaryArithmeticSyntax.ElementaryArithmeticSyntax ElementaryArithmetic.ElementaryArithmetic
 ArithmeticEquality.ArithmeticEquality ArithmeticLogicalDeductions.ArithmeticLogicalDeductions ArithmeticOrderDeductions.ArithmeticOrderDeductions
 ArithmeticCheckerProgram.ArithmeticCheckerProgram ArithmeticSelectedStampWitness.ArithmeticSelectedStampWitness.
Local Abbreviation fs:=(nat->term). Local Abbreviation var:=(unary TVar). Local Abbreviation app:=(binary TApp).
Local Abbreviation lam:=(binary TLam). Local Abbreviation pi:=(binary TPi). Local Abbreviation env:=(binary GExtend).
Local Abbreviation label:=ArithmeticRankedRedexProgram.app_stamp. Local Abbreviation op:=ArithmeticRankedRedexProgram.Application.
Local Abbreviation body_mark:=ArithmeticFusedOccurrenceCopyApplication.body_mark. Local Abbreviation word:=ArithmeticFusedOccurrenceCopyApplication.site_word.
Local Abbreviation orig:=ArithmeticOriginalApplicationOccurrences.origin. Local Abbreviation funds:=ArithmeticOccurrenceRouteLive.funds.
Local Abbreviation box:=ArithmeticOccurrenceRouteSteps.copy_tables. Local Abbreviation models:=ArithmeticOccurrenceCopyDescent.models.
Local Abbreviation move:=ArithmeticOccurrenceCopyDescent.move. Local Abbreviation carrier:=ArithmeticRankStampWitness.carrier.
Local Abbreviation shared:=ArithmeticSharedApplicationReturn.shared. Local Abbreviation retained:=ArithmeticApplicationOccurrenceReturn.at_site.
Local Abbreviation returned:=ArithmeticApplicationOccurrenceReturn.returned. Local Abbreviation ready:=ArithmeticSelectedStampLeaves.ready.
Local Abbreviation site:=ArithmeticUniformSweepSite.site. Local Abbreviation decorate:=ArithmeticLiftedPassInvariant.decorate.
Local Abbreviation edges:=ArithmeticUniformSweepProvenance.call_edges. Local Abbreviation call:=ArithmeticUniformSweepProvenance.call.
Local Abbreviation frame:=ArithmeticUniformSweepBetaSource.frame. Local Abbreviation worker:=ArithmeticUniformSweepBetaSource.worker.
Local Abbreviation cert:=ArithmeticUniformContractumSupply.certified. Local Abbreviation post:=ArithmeticUniformSweepBeta.post.
Local Abbreviation body:=ArithmeticFusedOccurrenceCopySelected.body. Local Abbreviation num:=ArithmeticOccurrenceVariableAction.num.
Local Abbreviation pars:=ArithmeticUniformRankedNodes.pars. Local Abbreviation src:=ArithmeticSelectedLambdaComparison.source.
Local Abbreviation typing:=ArithmeticTypedEnvironmentSyntax.typing.
Local Ltac field H:=first [exact H|exact (and_left _ _ _ H)|let u:=constr:(and_right _ _ _ H) in field u].

Definition at_input G fp e h fn x o u a (s:fs)
 (cp:derives G (move (box fp) Zero e h (app fn x)(body_mark o)u a))
 (raw:derives G (Eq u (app (s 2)(s 3))))(stamp:derives G (Eq a (label(s 10)(s 4)(s 5)))):
 derives G (move (box fp) Zero e h (app fn x)(body_mark o)(app(s 2)(s 3))(label(s 10)(s 4)(s 5))).
Proof. apply and_intro;[eapply ArithmeticFactTransport.transport;[|eapply and_left;exact cp]|eapply ArithmeticFactTransport.transport;[|eapply and_right;exact cp]];repeat first [split|exact tt|apply eq_reflexivity|exact raw|exact stamp]. Defined.

Theorem return_again G X p q fp init z H n D ann fn x C o j previous a oldlabel pred d old s r P cc l h
 (space:derives G (shared p fp init z (carrier(obs X)) H))(clock:derives G (Le (Succ(Succ Zero)) H))
 (source:derives G (orig X (Succ n)(env D ann)fn x C o))
 (outer:derives G (body X fp z n D ann (app fn x) C j (body_mark o) Zero previous a oldlabel))
 (depth:derives G (Eq (previous 1)(s 1)))(raw:derives G (Eq (a 9)(app(s 2)(s 3))))
 (stamp:derives G (Eq oldlabel (label(s 10)(s 4)(s 5))))
 (S:site G (decorate pred) p q d (op old) s (r 9))(D0:derives G (edges q old s r))
 (V:derives G (call (decorate pred) p d old s r))(F:frame G p old s d r P)
 (copy:derives G (cert (worker p s r d) cc l h))(finish:derives G (post p s r d l h)):
 derives G (returned X fp z (Succ Zero)(word z (a 6)(a 7))(Succ n)(env D ann)fn x C o s r l).
Proof.
 pose (exact_copy:=at_input G fp (a 6)(a 7)fn x o (a 9)oldlabel s ltac:(field outer) raw stamp).
 assert (cm:derives G (models(box fp))) by (pose (inc:=and_left _ _ _ (and_right _ _ _ (and_right _ _ _ space)));eapply and_left;eapply and_right;exact inc).
 pose (split:=ArithmeticOccurrenceCopyDescent.application _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ cm exact_copy).
 pose (grade:=and_left _ _ _ split).
 assert (labs:derives G (Eq (label(o 5)(s 4)(s 5))(label(s 10)(s 4)(s 5)))) by (apply ArithmeticCallCongruence.pair_equal;[exact grade|apply eq_reflexivity]).
 assert (input:derives G (move (box fp) Zero (a 6)(a 7)(app fn x)(body_mark o)(app(s 2)(s 3))(label(o 5)(s 4)(s 5)))).
 { apply and_intro;[eapply and_left;exact exact_copy|eapply ArithmeticFactTransport.transport;[|eapply and_right;exact exact_copy]].
   repeat first [split|exact tt|apply eq_reflexivity|apply symmetry;exact labs]. }
 pose (reached:=ArithmeticApplicationOccurrenceReturn.copied G X fp z H Zero Zero (Succ n)(env D ann)fn x C o n fn (o 10)x(o 12) Zero(a 6)(a 7)(s 2)(s 4)(s 3)(s 5)
  (and_left _ _ _ space)(ArithmeticCallBounds.forget_successor _ _ _ clock) cm
  (ArithmeticApplicationOccurrenceReturn.first G X fp z H _ _ _ _ _ _ (and_left _ _ _ space) ltac:(field space) source) input).
 eapply (ArithmeticSharedApplicationReturn.beta G X p q fp init (carrier(obs X)) z H (Succ Zero) (word z (a 6)(a 7)) _ _ _ _ _ _ pred d old s r P cc l h);
 [exact space|exact clock| |exact S|exact D0|exact V|exact F|exact copy|exact finish].
 eapply ArithmeticFirstApplicationReturn.align;[exact reached|eapply transitivity;[apply symmetry;field outer|exact depth]|apply eq_reflexivity|exact labs].
Qed.

(** A genuine function output forces the original variable to have been
    selected. Thus the next callee and stamp are exactly the preceding
    worker's argument and stamp. The operand grade follows independently
    from the original typing of the two children, which excludes self-use. *)
Theorem caller G X p q fp n D c x C o e h u a old d s r pred
 (M:derives G (ready X))(source:derives G (orig X n D (var c)x C o))
 (cm:derives G (models(box fp)))(cp:derives G (move (box fp) Zero e h (app(var c)x)(body_mark o)u a))
 (raw:derives G (Eq u(app(s 2)(s 3))))(stamp:derives G (Eq a(label(s 10)(s 4)(s 5))))
 (S:site G (decorate pred) p q d (op old) s (r 9))(V:derives G (call (decorate pred) p d old s r)):
 derives G (And (num (box fp) c Zero)(And (Eq (s 2)e)(And (Eq (s 4)h)(And (Eq (s 7)(o 3))(Eq (s 10)(o 5)))))).
Proof.
 pose (input:=at_input G fp e h (var c)x o u a s cp raw stamp).
 pose (split:=ArithmeticOccurrenceCopyDescent.application _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ cm input).
 pose (lr:=and_right _ _ _ split).
 pose (step:=and_left _ _ _ (ArithmeticLiftedPassEdges.children _ _ _ _ _ _ _ _ _ _ _ _ V)).
 pose (P0:=ArithmeticLiftedPassInvariant.graphs _ _ _ _ (ArithmeticUniformSweepSite.enabled S)).
 pose (head:=ArithmeticFusedSymbolicApplicationGrade.numeral G (box fp) Zero c (o 10)e h (s 2)(s 4)
  (ArithmeticLiftedPassStorage.fields p)(s 1)(r 2)(r 3)(r 4) cm ltac:(field P0) (and_left _ _ _ lr) step).
 pose (ty:=and_left _ _ _ source).
 pose (none:=ArithmeticFusedSymbolicApplicationGrade.no_self G (obs X)n D c x (o 0)(o 1)(box fp) Zero (and_left _ _ _ M) cm
  (and_left _ _ _ head) ltac:(field ty) ltac:(field ty)).
 pose (stamps:=and_right _ _ _ (and_right _ _ _ source)).
 assert (oldrank:derives G (ArithmeticRankedRedexCases.entry (src X) Zero n x (o 12)(o 3)(o 13)))
  by (eapply and_left;eapply and_right;eapply and_left;do 3 eapply and_right;exact stamps).
 assert (oldmod:derives G (ArithmeticRankedRedexCases.model_at (src X))) by (unfold src,ArithmeticRankedRedexCases.model_at;field M).
 pose (tables:=and_left _ _ _ (ArithmeticUniformSweepSite.supplied0 S)).
 pose (same:=ArithmeticFusedSymbolicCopyGrade.keep G (src X)(pars p)(s 0)(s 1)(s 3)(s 5)(s 7)(s 8) Zero n x (o 12)(o 3)(o 13)(box fp) Zero e h oldmod oldrank
  ltac:(field tables)(snd(ArithmeticUniformSweepSite.checked S))cm (and_right _ _ _ lr) none).
 apply and_intro;[field head|apply and_intro;[field head|apply and_intro;[field head|apply and_intro;apply symmetry;first [exact same|field split]]]].
Qed.
End ArithmeticFusedOccurrenceCopyNext.
Print Assumptions ArithmeticFusedOccurrenceCopyNext.return_again.
Print Assumptions ArithmeticFusedOccurrenceCopyNext.caller.
