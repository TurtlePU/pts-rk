(** A substitution preserves a reached application root and acts on both
    operands with the same action. For a previously contracted caller, only
    its certified action suffix needs to be extended. *)
From Stdlib Require Import Lists.List.
From PTSrk.SelfConsistency Require Import StructuralCodes ElementaryArithmeticSyntax ElementaryArithmetic ArithmeticEquality ArithmeticLogicalDeductions ArithmeticCheckerProgram ArithmeticBinaryConstructors ArithmeticCallSyntax ArithmeticFactTransport ArithmeticRankedRedexProgram ArithmeticOccurrenceRoutes ArithmeticOccurrenceRouteBudget ArithmeticOccurrenceRouteSteps ArithmeticOccurrenceRouteLive ArithmeticOccurrenceCopyDescent ArithmeticOccurrenceApplicationImages ArithmeticOccurrenceRouteAlternatives ArithmeticApplicationRouteSplitSyntax ArithmeticApplicationRouteSplitSetup ArithmeticApplicationRouteSuffix ArithmeticRetainedRouteOperations ArithmeticSourceModelWitnesses ArithmeticSuperdevelopmentSubstitutionInduction.
Module ArithmeticApplicationRouteSplitCopy.
Import ListNotations StructuralCodes ElementaryArithmeticSyntax.ElementaryArithmeticSyntax ElementaryArithmetic.ElementaryArithmetic ArithmeticEquality.ArithmeticEquality ArithmeticLogicalDeductions.ArithmeticLogicalDeductions ArithmeticCheckerProgram.ArithmeticCheckerProgram ArithmeticBinaryConstructors.ArithmeticBinaryConstructors ArithmeticSuperdevelopmentSubstitutionInduction.ArithmeticSuperdevelopmentSubstitutionInduction ArithmeticApplicationRouteSplitSyntax.ArithmeticApplicationRouteSplitSyntax.
Local Abbreviation fs:=(nat->term).
Local Abbreviation rn:=rename_term.
Local Abbreviation app:=(binary TApp).
Local Abbreviation mark:=ArithmeticRankedRedexProgram.app_stamp.
Local Abbreviation seed:=ArithmeticApplicationRouteSplitSetup.seed.
Local Abbreviation box:=ArithmeticOccurrenceRouteSteps.copy_tables.
Local Abbreviation moves:=ArithmeticOccurrenceCopyDescent.move.
Local Abbreviation width:=ArithmeticOccurrenceRouteBudget.width.
Local Abbreviation append:=ArithmeticOccurrenceRoutes.append.
Local Ltac get A:=first [exact A|exact (and_left _ _ _ A)|let x:=constr:(and_right _ _ _ A) in get x].
Lemma output_ren p d w n u a f:rename_formula f (output p d w n u a)=output (ren f p)(rn f d)(rn f w)(rn f n)(rn f u)(rn f a).
Proof. unfold output,ArithmeticOccurrenceRouteAlternatives.output;cbn [rename_formula];rewrite !branch_ren;reflexivity. Qed.
Definition retain G p d w n u a s k x e u' a' (M:derives G (seed p))(H:derives G (Le(Succ d)(p 13)))(O:derives G (kept p d w (Succ n) u a s))(F:derives G (moves(box p) k x e u a u' a')):derives G (output p (Succ d)(append(width(p 12))d w k x e)n u' a').
Proof.
 assert (S:derives G (moves(box p) k x e (app (s 0)(s 1))(mark (p 21)(s 2)(s 3)) u' a')) by (apply and_intro;[eapply ArithmeticFactTransport.transport;[|eapply and_left;exact F]|eapply ArithmeticFactTransport.transport;[|eapply and_right;exact F]];repeat first [split|exact tt|apply eq_reflexivity|get O]).
 eapply (ArithmeticOccurrenceApplicationImages.children G (box p) k x e (s 0)(s 1)(s 2)(s 3)(p 21) u' a');[get M|exact S|].
 intros J g y v b c m eu ea left right;rewrite output_ren,ArithmeticRetainedRouteOperations.append_ren.
 pose proof (m _ M) as mm;rewrite ArithmeticApplicationRouteSplitSetup.seed_ren in mm;pose proof (m _ O) as oo;change (derives J (rename_formula g (body false p d w (Succ n) u a s))) in oo;rewrite body_ren in oo.
 eapply ArithmeticApplicationRouteSplitSetup.keep;[exact eu|exact ea|eapply (ArithmeticOccurrenceRouteLive.copy _ _ _ (rn g(p 13)));[get mm|exact (m _ H)|get oo|exact left]|eapply (ArithmeticOccurrenceRouteLive.copy _ _ _ (rn g(p 13)));[get mm|exact (m _ H)|get oo|exact right]].
Defined.
Definition at_branch G ret p d w n u a k x e u' a' (M:derives G (seed p))(H:derives G (Le (Succ d)(p 13)))(O:derives G (branch ret p d w (Succ n) u a))(F:derives G (moves (box p) k x e u a u' a')):derives G (output p (Succ d)(append(width(p 12))d w k x e)n u' a').
Proof.
 eapply (open_branch G ret p d w (Succ n) u a);[exact O|];intros J g s m B V;rewrite output_ren,ArithmeticRetainedRouteOperations.append_ren.
 pose proof (m _ M) as mm;rewrite ArithmeticApplicationRouteSplitSetup.seed_ren in mm;pose proof (m _ F) as ff;rewrite ArithmeticOccurrenceCopyDescent.move_ren in ff.
 destruct ret;[eapply ArithmeticApplicationRouteSuffix.copy;[exact mm|exact (m _ H)|exact B|exact V|exact ff]|eapply retain;[exact mm|exact (m _ H)|exact V|exact ff]].
Defined.
Theorem copy G p d w n u a k x e u' a' (M:derives G (seed p))(H:derives G (Le (Succ d)(p 13)))(O:derives G (output p d w (Succ n) u a))(F:derives G (moves (box p) k x e u a u' a')):derives G (output p (Succ d)(append(width(p 12))d w k x e)n u' a').
Proof. eapply or_elim;[exact O|eapply (at_branch _ false);[apply under;exact M|apply under;exact H|apply here|apply under;exact F]|eapply (at_branch _ true);[apply under;exact M|apply under;exact H|apply here|apply under;exact F]]. Qed.
End ArithmeticApplicationRouteSplitCopy.
Print Assumptions ArithmeticApplicationRouteSplitCopy.copy.
