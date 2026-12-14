(** The induction cases follow the edges of the actual route and its two
    child occurrences. Copying appends the real lifted replacement to the
    body's word; a sweep leaves both words unchanged. *)
From Stdlib Require Import Lists.List.
From PTSrk.SelfConsistency Require Import StructuralCodes ElementaryArithmeticSyntax ElementaryArithmetic ArithmeticEquality ArithmeticLogicalDeductions ArithmeticOrderDeductions ArithmeticCheckerProgram ArithmeticCheckerFacts ArithmeticFactTransport ArithmeticCallSyntax ArithmeticBinaryConstructors ArithmeticTableAppend ArithmeticRankedRedexProgram ArithmeticLiftedPassProgram ArithmeticLiftedPassConstructors ArithmeticOccurrenceRoutes ArithmeticOccurrenceRouteBudget ArithmeticOccurrenceRouteSteps ArithmeticOccurrenceRouteLive ArithmeticOccurrenceCopyDescent ArithmeticOccurrenceBinderSweep ArithmeticOccurrenceBinderAction ArithmeticRetainedRouteSyntax ArithmeticSourceModelWitnesses ArithmeticSuperdevelopmentSubstitutionInduction.
Module ArithmeticRetainedRouteOperations.
Import ListNotations StructuralCodes ElementaryArithmeticSyntax.ElementaryArithmeticSyntax ElementaryArithmetic.ElementaryArithmetic ArithmeticEquality.ArithmeticEquality ArithmeticLogicalDeductions.ArithmeticLogicalDeductions ArithmeticOrderDeductions.ArithmeticOrderDeductions ArithmeticCheckerProgram.ArithmeticCheckerProgram ArithmeticBinaryConstructors.ArithmeticBinaryConstructors ArithmeticSuperdevelopmentSubstitutionInduction.ArithmeticSuperdevelopmentSubstitutionInduction ArithmeticRetainedRouteSyntax.ArithmeticRetainedRouteSyntax.
Local Abbreviation fs:=(nat->term).
Local Abbreviation rn:=rename_term.
Local Abbreviation lam:=(binary TLam).
Local Abbreviation bind:=ArithmeticRankedRedexProgram.binder_stamp.
Local Abbreviation app:=ArithmeticOccurrenceRoutes.append.
Local Abbreviation width:=ArithmeticOccurrenceRouteBudget.width.
Local Abbreviation moves:=ArithmeticOccurrenceCopyDescent.move.
Local Abbreviation box:=ArithmeticOccurrenceRouteSteps.copy_tables.
Local Abbreviation seen:=ArithmeticLiftedPassConstructors.seen.
Local Ltac get A:=first [exact A|exact (and_left _ _ _ A)|let q:=constr:(and_right _ _ _ A) in get q].
Lemma seed_ren p f:rename_formula f (seed p)=seed (ren f p).
Proof. unfold seed,ArithmeticOccurrenceRouteLive.funds,ArithmeticOccurrenceRoutes.tables,ArithmeticOccurrenceRouteBudget.reserve,ArithmeticLiftedPassConstructors.tables,ArithmeticOccurrenceRouteLive.triple;cbn [rename_formula];rewrite ArithmeticOccurrenceRoutes.model_ren,ArithmeticLiftedPassProgram.model_ren,ArithmeticOccurrenceCopyDescent.models_ren.
 unfold ArithmeticOccurrenceRouteBudget.whole,ArithmeticOccurrenceRoutes.query,ArithmeticOccurrenceRouteBudget.cells;rewrite ArithmeticCallSyntax.invoke_rename;cbn [map rename_term];rewrite ArithmeticOccurrenceRouteLive.width_ren;reflexivity. Qed.
Lemma append_ren z d w k x e f:rn f (app (width z) d w k x e)=app (width(rn f z))(rn f d)(rn f w)(rn f k)(rn f x)(rn f e).
Proof. unfold app,ArithmeticTableAppend.append,ArithmeticOccurrenceRoutes.code;cbn [rename_term];rewrite ArithmeticOccurrenceRouteLive.width_ren,ArithmeticCallSyntax.invoke_rename;reflexivity. Qed.
Definition start G p (M:derives G (seed p)):derives G (output p Zero Zero (p 14)(raw0 p)(old p)).
Proof. eapply (pack G p Zero Zero _ _ _ (p 15)(p 16)(p 19)(p 20) Zero);apply and_intro;[apply eq_reflexivity|apply and_intro;[apply eq_reflexivity|apply and_intro;eapply (ArithmeticOccurrenceRouteLive.start _ _ _ (p 13));[get M|get M|get M|get M]]]. Defined.
Definition copy_row G p d w n u a y v b c s k x e u' a' (M:derives G (seed p))(D:derives G (Le (Succ d)(p 13)))(I:derives G (children p d w (Succ n) u a y v b c s))(E:derives G (moves (box p) k x e u a u' a')):derives G (output p (Succ d)(app(width(p 12))d w k x e) n u' a').
Proof.
 assert (L:derives G (moves (box p) k x e (lam y v)(bind (p 17)(p 18)b c) u' a')) by (apply and_intro;[eapply ArithmeticFactTransport.transport;[|eapply and_left;exact E]|eapply ArithmeticFactTransport.transport;[|eapply and_right;exact E]];repeat first [split|exact tt|apply eq_reflexivity|get I]).
 eapply (ArithmeticOccurrenceBinderAction.children G (box p) k x e y v b c (p 17)(p 18) u' a');[get M|exact L|].
 intros K f y' v' b' c' e' m U A acts;rewrite output_ren,append_ren.
 pose proof (m _ I) as i;rewrite children_ren in i;pose proof (m _ M) as mm;rewrite seed_ren in mm.
 eapply (pack _ _ _ _ _ _ _ y' v' b' c' (app(width(rn f(p 12)))(rn f d)(rn f s)(Succ(rn f k)) e' (rn f e))).
 apply and_intro;[exact U|apply and_intro;[exact A|apply and_intro]].
 - eapply ArithmeticOccurrenceRouteLive.copy;[get mm|exact (m _ D)|get i|get acts].
 - eapply ArithmeticOccurrenceRouteLive.copy;[get mm|exact (m _ D)|get i|get acts].
Defined.
Theorem copied G p d w n u a k x e u' a' (M:derives G (seed p))(D:derives G (Le (Succ d)(p 13)))(I:derives G (output p d w (Succ n) u a))(E:derives G (moves (box p) k x e u a u' a')):derives G (output p (Succ d)(app(width(p 12))d w k x e) n u' a').
Proof.
 eapply (open_output G p d w (Succ n) u a);[exact I|];intros K f y v b c s m H;rewrite output_ren,append_ren.
 eapply copy_row;[pose proof (m _ M) as mm;rewrite seed_ren in mm;exact mm|exact (m _ D)|exact H|pose proof (m _ E) as ee;rewrite ArithmeticOccurrenceCopyDescent.move_ren in ee;exact ee].
Qed.
Definition sweep_row G p d w n u a y v b c s u' a' (M:derives G (seed p))(D:derives G (Le (Succ d)(p 13)))(I:derives G (children p d w n u a y v b c s))(E:derives G (seen (pass p) n u a u' a')):derives G (output p (Succ d) w n u' a').
Proof.
 assert (L:derives G (seen (pass p) n (lam y v)(bind (p 17)(p 18)b c) u' a')) by (eapply ArithmeticFactTransport.transport;[|exact E];repeat first [split|exact tt|apply eq_reflexivity|get I]).
 eapply (ArithmeticOccurrenceBinderSweep.children G (pass p) n y v b c (p 17)(p 18) u' a');[get M|exact L|].
 intros K f y' v' b' c' m U A lt rt;rewrite output_ren.
 pose proof (m _ I) as i;rewrite children_ren in i;pose proof (m _ M) as mm;rewrite seed_ren in mm.
 eapply (pack _ _ _ _ _ _ _ y' v' b' c' (rn f s)).
 apply and_intro;[exact U|apply and_intro;[exact A|apply and_intro]].
 - eapply ArithmeticOccurrenceRouteLive.sweep;[get mm|exact (m _ D)|get i|exact lt].
 - eapply ArithmeticOccurrenceRouteLive.sweep;[get mm|exact (m _ D)|get i|exact rt].
Defined.
Theorem swept G p d w n u a u' a' (M:derives G (seed p))(D:derives G (Le (Succ d)(p 13)))(I:derives G (output p d w n u a))(E:derives G (seen (pass p) n u a u' a')):derives G (output p (Succ d) w n u' a').
Proof.
 eapply (open_output G p d w n u a);[exact I|];intros K f y v b c s m H;rewrite output_ren.
 eapply sweep_row;[pose proof (m _ M) as mm;rewrite seed_ren in mm;exact mm|exact (m _ D)|exact H|pose proof (m _ E) as ee;unfold seen in ee;rewrite ArithmeticLiftedPassProgram.fact_ren in ee;exact ee].
Qed.
End ArithmeticRetainedRouteOperations.
Print Assumptions ArithmeticRetainedRouteOperations.copied.
Print Assumptions ArithmeticRetainedRouteOperations.swept.
