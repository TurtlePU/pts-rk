(** The selected variable call initializes the actual remaining pass at
    its predecessor cap, including when the physical operand is generated.
    Both occurrence observers use the label on this very live history. *)
From Stdlib Require Import Lists.List.
From PTSrk.SelfConsistency Require Import StructuralCodes ElementaryArithmeticSyntax ElementaryArithmetic ArithmeticEquality ArithmeticLogicalDeductions
 ArithmeticDomainSyntax ArithmeticCheckerProgram ArithmeticBinaryConstructors ArithmeticHereditaryNormalSetup ArithmeticParallelPassObservation ArithmeticObservedPassScope
 ArithmeticUniformSweepSite ArithmeticUniformSweepBetaSource ArithmeticUniformHistoryStamp ArithmeticFusedSelectedObserver ArithmeticFusedSelectedClassifier
 ArithmeticFusedSelectedLive ArithmeticFusedSelectedOrigins ArithmeticFusedSelectedCall ArithmeticFusedSymbolicClassifierAdvance ArithmeticFusedSymbolicClassifierRank
 ArithmeticSelectedStampLeaves ArithmeticSelectedStampWitness ArithmeticLambdaCallOrigin ArithmeticTypedOffsetPrefix ArithmeticFreshProductGrades
 ArithmeticTypedEnvironmentSyntax ArithmeticWorkerBodyLabelledLambda ArithmeticRankedLookupInterfaces ArithmeticOccurrenceCopyDescent
 ArithmeticSourceStageSelection ArithmeticSourceModelWitnesses ArithmeticSuperdevelopmentSubstitutionInduction.
Module ArithmeticFusedSelectedStart.
Import ListNotations StructuralCodes ElementaryArithmeticSyntax.ElementaryArithmeticSyntax ElementaryArithmetic.ElementaryArithmetic
 ArithmeticCheckerProgram.ArithmeticCheckerProgram ArithmeticEquality.ArithmeticEquality ArithmeticLogicalDeductions.ArithmeticLogicalDeductions ArithmeticBinaryConstructors.ArithmeticBinaryConstructors
 ArithmeticSelectedStampWitness.ArithmeticSelectedStampWitness.
Local Abbreviation fs:=(nat->term). Local Abbreviation rn:=rename_term. Local Abbreviation act:=ArithmeticSuperdevelopmentSubstitutionInduction.ren.
Local Abbreviation mv:=ArithmeticSourceModelWitnesses.extends. Local Abbreviation supp:=ArithmeticUniformSweepSite.supplied.
Local Abbreviation permit:=ArithmeticUniformSweepSite.allowed. Local Abbreviation live:=ArithmeticUniformHistoryStamp.live.
Local Abbreviation lexical:=ArithmeticFusedSelectedOrigins.motive. Local Abbreviation root:=ArithmeticFusedSelectedCall.root.
Local Abbreviation inp:=ArithmeticLambdaCallOrigin.input. Local Abbreviation orig:=ArithmeticLambdaCallOrigin.origin.
Local Abbreviation slots:=ArithmeticFusedSymbolicClassifierRank.slots. Local Abbreviation owners:=ArithmeticFusedSelectedClassifier.owners.
Local Abbreviation keep:=ArithmeticFusedSelectedLive.keep. Local Abbreviation box:=ArithmeticFusedSelectedClassifier.box.
Local Abbreviation frame:=ArithmeticUniformSweepBetaSource.frame. Local Abbreviation advance:=ArithmeticFusedSymbolicClassifierAdvance.advanced.

Definition started p q d n t:=And (supp p q d)(And (permit lexical p q)(live lexical p d n t Zero)).
Definition resume G (q:fs) d n t B operand Z:=
 forall K f p copy old mark argument,mv G K f->derives K (started p (act f q)(rn f d)(rn f n)(rn f t))->
 derives K (ArithmeticOccurrenceCopyDescent.models copy)->
 derives K (ArithmeticOccurrenceCopyDescent.move copy Zero (rn f operand) argument (rn f B) old (rn f t)mark)->
 derives K (Eq (p 15)(rn f n))->derives K (Eq (p 22)argument)->derives K (Eq (p 24)old)->
 derives K (Eq (p 21)(rn f operand))->derives K (Eq (p 23)(rn f B))->derives K (Eq (p 19)Zero)->
 derives K (rename_formula f Z).

Theorem at_selected G X a p s r old d P body U V l h tag flag cut D x A B i j left new control Z
 (M:derives G (ArithmeticSelectedStampLeaves.ready X))(F:frame G p old s d r P)
 (initial:derives G (inp X (root(s 1)a)body))(saved:derives G (orig X (root(s 1)a)body U V l h tag flag))
 (prefix:derives G (ArithmeticTypedOffsetPrefix.state (prefixes X)(Succ(s 1))(ArithmeticFreshProductGrades.ctx (root(s 1)a))cut D))
 (operator:derives G (ArithmeticTypedEnvironmentSyntax.typing (obs X)(Add (Succ(s 1))cut)D(unary TVar x)(binary TPi A B)))
 (index:derives G (ArithmeticWorkerBodyLabelledLambda.number (obs X)x cut))
 (grades:derives G (ArithmeticRankedLookupInterfaces.grades (obs X)(Add(Succ(s 1))cut) D A B i (s 7) j (s 10)))
 (R:advance G (s 1)(a 3)(r 6)left new)(observes:derives G (ArithmeticParallelPassObservation.frame control))
 (go:resume G control d (s 1)new(a 3)(r 6) Z):derives G Z.
Proof.
 eapply (ArithmeticFusedSelectedCall.at_selected G X a p s r old d P body U V l h tag flag cut D x A B i j left new (ArithmeticObservedPassScope.cost control)Z
 M F initial saved prefix operator index grades R).
 intros J f Y oldLabel oldFlag m _ _ _ W R0 C0 T K g v C mark flag' mg packet.
 pose (q:=slots Y (act f p)(act f s)(act f r)(rn f d)(rn f(a 3))oldLabel oldFlag (rn f new)W R0 C0 T).
 pose (o:=owners Y (act f p));pose (k:=keep v (act g q)(act g o)).
 pose (fg:=fun t=>g(f t));pose (ctrl:=act fg control).
 pose (both:=ArithmeticSourceStageSelection.compose G J K f g m mg).
 pose proof (both _ observes) as F0;rewrite ArithmeticParallelPassObservation.frame_rename in F0.
 assert (obj:ArithmeticFusedSelectedObserver.packet K v (act g q)(act g o)(ArithmeticObservedPassScope.cost ctrl) C mark flag').
 { unfold ctrl;rewrite <-ArithmeticObservedPassScope.cost_ren;unfold fg;rewrite <-rename_term_comp;exact packet. }
 pose (history:=ArithmeticFusedSelectedLive.at_pass K v (act g q)(act g o) ctrl C mark flag' obj F0).
 pose (cp:=ArithmeticFusedSelectedClassifier.occurrence _ _ _ _ _ _ _ _ obj).
 unfold q,act in history,cp;cbn [slots rename_term] in history,cp;rewrite !rename_term_comp in history,cp.
 rewrite ArithmeticDomainSyntax.rename_formula_comp.
 eapply (go K fg k (box (act g q) C)(rn g oldLabel)mark(rn fg (r 7)) both).
 { exact history. }
 { eapply and_left;exact cp. }
 { pose proof (and_right _ _ _ (ArithmeticFusedSelectedClassifier.occurrence _ _ _ _ _ _ _ _ obj)) as edge.
   change (derives K (ArithmeticOccurrenceCopyDescent.move (box (act g q) C) Zero (rn g(rn f(r 6)))(rn g(rn f(r 7)))
   (rn g(rn f(a 3)))(rn g oldLabel)(rn g(rn f new))mark)) in edge.
   rewrite !rename_term_comp in edge;exact edge. }
 all:unfold k,keep,q,act,fg;cbn [slots box rename_term];rewrite ?rename_term_comp;apply eq_reflexivity.
Qed.
End ArithmeticFusedSelectedStart.
Print Assumptions ArithmeticFusedSelectedStart.at_selected.
