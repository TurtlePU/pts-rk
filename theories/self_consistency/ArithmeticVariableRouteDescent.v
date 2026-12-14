(** Bounded descent finds the actual selecting substitution of an original
    variable whenever its endpoint is a lambda. This gives the prior lexical
    variable, the raw argument, the copied decoration, and the remaining
    route starting at that very argument. *)
From Stdlib Require Import Lists.List.
From PTSrk.SelfConsistency Require Import StructuralCodes ElementaryArithmeticSyntax ElementaryArithmetic ArithmeticEquality ArithmeticLogicalDeductions ArithmeticOrderDeductions ArithmeticDiscreteOrder ArithmeticFactTransport ArithmeticCallBounds ArithmeticCheckerProgram ArithmeticCheckerFacts ArithmeticArgumentPruning ArithmeticTreeDeductions ArithmeticBinaryConstructors ArithmeticLiftedPassProgram ArithmeticOccurrenceRoutes ArithmeticOccurrenceRouteBudget ArithmeticOccurrenceRouteSteps ArithmeticOccurrenceRouteLive ArithmeticOccurrenceCopyDescent ArithmeticOccurrenceRouteObservers ArithmeticOccurrenceRouteInduction ArithmeticRetainedRouteSyntax ArithmeticRetainedRouteOperations ArithmeticOccurrenceVariableAction ArithmeticVariableRouteSyntax ArithmeticVariableRouteBounds ArithmeticVariableRootEvent ArithmeticSuperdevelopmentSubstitutionInduction.
Module ArithmeticVariableRouteDescent.
Import ListNotations StructuralCodes ElementaryArithmeticSyntax.ElementaryArithmeticSyntax ElementaryArithmetic.ElementaryArithmetic ArithmeticEquality.ArithmeticEquality ArithmeticLogicalDeductions.ArithmeticLogicalDeductions ArithmeticOrderDeductions.ArithmeticOrderDeductions ArithmeticDiscreteOrder.ArithmeticDiscreteOrder ArithmeticCheckerProgram.ArithmeticCheckerProgram ArithmeticBinaryConstructors.ArithmeticBinaryConstructors ArithmeticSuperdevelopmentSubstitutionInduction.ArithmeticSuperdevelopmentSubstitutionInduction ArithmeticVariableRouteSyntax.ArithmeticVariableRouteSyntax.
Local Abbreviation fs:=(nat->term).
Local Abbreviation rn:=rename_term.
Local Abbreviation var:=(unary TVar).
Local Abbreviation lam:=(binary TLam).
Local Abbreviation seed:=ArithmeticVariableRouteBounds.seed.
Local Abbreviation setup:=ArithmeticVariableRouteBounds.setup.
Local Abbreviation head:=ArithmeticOccurrenceRouteInduction.head.
Local Abbreviation table:=ArithmeticRetainedRouteSyntax.pass.
Local Abbreviation box:=ArithmeticOccurrenceRouteSteps.copy_tables.
Local Abbreviation move:=ArithmeticOccurrenceCopyDescent.move.
Local Abbreviation width:=ArithmeticOccurrenceRouteBudget.width.
Local Abbreviation append:=ArithmeticOccurrenceRoutes.append.
Local Abbreviation graph:=ArithmeticLiftedPassProgram.fact.
Local Ltac get A:=first [exact A|exact (and_left _ _ _ A)|let x:=constr:(and_right _ _ _ A) in get x].
Definition retain_copy G p d w n u a s k x e u' a' (M:derives G (seed p))(P:derives G (head p d w (Succ n) u a))(O:derives G (kept p d w (Succ n) u a s))(F:derives G (move(box p) k x e u a u' a')):derives G (output p (Succ d)(append(width(p 12))d w k x e)n u' a').
Proof.
 assert (R:derives G (move(box p)k x e (var(s 0))(p 16)u' a')) by (apply and_intro;[eapply ArithmeticFactTransport.transport;[|eapply and_left;exact F]|eapply ArithmeticFactTransport.transport;[|eapply and_right;exact F]];repeat first [split|exact tt|apply eq_reflexivity|get O]).
 assert (anchor:derives G (head p d w (Succ n)(var(s 0))(p 16))) by (eapply ArithmeticFactTransport.transport;[|exact P];repeat first [split|exact tt|apply eq_reflexivity|get O]).
 assert (now:derives G (Le n(p 12))) by (apply ArithmeticCallBounds.forget_successor;get O).
 pose proof (and_left _ _ _ M) as funds;assert (bound:derives G (Le u'(p 0))) by (eapply (transitive G u' (p 3));[apply reflects;exact (ArithmeticCheckerFacts.field_bound G _ _ Substitute _ 3 (and_left _ _ _ F))|eapply transitive;[get funds|exact (ArithmeticOccurrenceRouteObservers.room _ _ _ M)]]).
 eapply (ArithmeticOccurrenceVariableAction.copy G (box p) k x e (s 0)(p 16) u' a');[get M|exact R|];intros J g m.
 pose proof (m _ M) as mm;rewrite ArithmeticVariableRouteBounds.seed_ren in mm;pose proof (m _ R) as rr;rewrite ArithmeticOccurrenceCopyDescent.move_ren,ArithmeticArgumentPruning.unary_rename in rr;pose proof (m _ anchor) as aa;rewrite ArithmeticOccurrenceRouteInduction.head_ren,ArithmeticArgumentPruning.unary_rename in aa.
 split;[intros c U V|intros N T A];rewrite output_ren,ArithmeticRetainedRouteOperations.append_ren.
 - eapply ArithmeticVariableRouteBounds.keep;[eapply ArithmeticVariableRouteBounds.code_bound;[exact U|exact (m _ bound)]|exact (m _ now)|exact U|exact V].
 - eapply ArithmeticVariableRootEvent.record;[exact mm|exact (m _ now)|exact aa|exact N|exact rr|exact T|exact A].
Defined.
Definition use_copy G b p d w n u a k x e u' a' (M:derives G (seed p))(H:derives G (Le (Succ d)(p 13)))(P:derives G (head p d w (Succ n) u a))(O:derives G (branch b p d w (Succ n) u a))(F:derives G (move(box p) k x e u a u' a')):derives G (output p (Succ d)(append(width(p 12))d w k x e)n u' a').
Proof.
 eapply (open_branch G b p d w (Succ n) u a);[exact O|];intros J g s m BD C;rewrite output_ren,ArithmeticRetainedRouteOperations.append_ren.
 pose proof (m _ M) as mm;rewrite ArithmeticVariableRouteBounds.seed_ren in mm;pose proof (m _ F) as ff;rewrite ArithmeticOccurrenceCopyDescent.move_ren in ff;pose proof (m _ P) as pp;rewrite ArithmeticOccurrenceRouteInduction.head_ren in pp.
 destruct b;[eapply ArithmeticVariableRouteBounds.copied;[exact mm|exact (m _ H)|exact BD|exact C|exact ff]|eapply retain_copy;[exact mm|exact pp|exact C|exact ff]].
Defined.
Definition use_sweep G b p d w n u a u' a' (M:derives G (seed p))(H:derives G (Le (Succ d)(p 13)))(O:derives G (branch b p d w n u a))(R:derives G (graph(p 6)(p 7)n u a u' a')):derives G (output p (Succ d)w n u' a').
Proof.
 eapply (open_branch G b p d w n u a);[exact O|];intros J g s m BD C;rewrite output_ren;pose proof (m _ M) as mm;rewrite ArithmeticVariableRouteBounds.seed_ren in mm;pose proof (m _ R) as rr;rewrite ArithmeticLiftedPassProgram.fact_ren in rr.
 destruct b;[eapply ArithmeticVariableRouteBounds.swept;[exact mm|exact (m _ H)|exact BD|exact C|exact rr]|].
 assert (atvar:derives J (graph (rn g(p 6))(rn g(p 7))(rn g n)(var(s 0))(rn g(p 16))(rn g u')(rn g a'))) by (eapply ArithmeticFactTransport.transport;[|exact rr];repeat first [split|exact tt|apply eq_reflexivity|get C]).
 pose proof (ArithmeticOccurrenceVariableAction.sweep J (table(ren g p))(rn g n)(s 0)(rn g(p 16))(rn g u')(rn g a') ltac:(get mm) atvar) as vu;eapply ArithmeticVariableRouteBounds.keep;[apply BD;cbn;auto|get C|get vu|get vu].
Defined.
Definition rules:ArithmeticOccurrenceRouteInduction.laws target setup.
Proof.
 constructor.
 - intros G p M;apply ArithmeticVariableRouteBounds.start;exact M.
 - intros G p d w n u a u' a' M H P O R;eapply or_elim;[exact O|eapply (use_sweep _ false);[apply under;exact M|apply under;exact H|apply here|apply under;exact R]|eapply (use_sweep _ true);[apply under;exact M|apply under;exact H|apply here|apply under;exact R]].
 - intros G p d w n u a k x e u' a' M H P O R;eapply or_elim;[exact O|eapply (use_copy _ false);[apply under;exact M|apply under;exact H|apply under;exact P|apply here|apply under;exact R]|eapply (use_copy _ true);[apply under;exact M|apply under;exact H|apply under;exact P|apply here|apply under;exact R]].
Defined.
Theorem classify G p d w n u a (M:derives G (seed p))(F:derives G (Le d(p 13)))(P:derives G (head p d w n u a)):derives G (output p d w n u a).
Proof. eapply (ArithmeticOccurrenceRouteInduction.run target setup rules);[pose proof (and_left _ _ _ M) as f;get f|exact M|exact F|exact P]. Qed.
Theorem generated G p d w n u a A t (M:derives G (seed p))(F:derives G (Le d(p 13)))(P:derives G (head p d w n u a))(E:derives G (Eq u(lam A t))):derives G (branch true p d w n u a).
Proof. eapply or_elim;[exact (classify _ _ _ _ _ _ _ M F P)| |apply here];eapply (open_branch _ false p d w n u a);[apply here|];intros J g s m bound O;pose proof (m _ (under _ _ _ E)) as eq;cbn [rename_formula] in eq;rewrite binary_rename in eq;apply false_elim;eapply ArithmeticTreeDeductions.unary_distinct;[|eapply transitivity;[apply symmetry;exact eq|eapply and_left;exact O]];discriminate. Qed.
End ArithmeticVariableRouteDescent.
Print Assumptions ArithmeticVariableRouteDescent.generated.
