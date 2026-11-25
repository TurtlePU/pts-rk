(** Numerical room supplied by the selected source beta histories. *)
From Stdlib Require Import Lists.List Lia.
From PTSrk.SelfConsistency Require Import StructuralCodes ElementaryArithmeticSyntax ElementaryArithmetic ArithmeticLogicalDeductions ArithmeticOrderDeductions
 ArithmeticCheckerProgram ArithmeticHereditaryNormalSetup ArithmeticSourceLocations ArithmeticSourceBetaLeafCases ArithmeticSourceBinderTrip
 ArithmeticTypedSourceBetaFrame ArithmeticTypedSourceImageBinders ArithmeticTypedSourceParallelFunding ArithmeticTypedSourceReadbackWindow ArithmeticTypedSourceImages
 ArithmeticAuxiliaryTypingConstructors ArithmeticNormalizedProgram ArithmeticTypedModelSyntax ArithmeticSourceBinderPass ArithmeticTypedSourceTransfer
 ArithmeticGreedyBoundedEndpoint ArithmeticGreedyLocalPrice ArithmeticTermTowerBounds ArithmeticBinderContextRoom ArithmeticFusedSpineLength.
Module ArithmeticSourceBetaCommonRoom.
Import ListNotations StructuralCodes ElementaryArithmeticSyntax.ElementaryArithmeticSyntax ElementaryArithmetic.ElementaryArithmetic
 ArithmeticLogicalDeductions.ArithmeticLogicalDeductions ArithmeticCheckerProgram.ArithmeticCheckerProgram ArithmeticHereditaryNormalSetup.ArithmeticHereditaryNormalSetup
 ArithmeticSourceLocations.ArithmeticSourceLocations.
Local Abbreviation srt:=(unary TSort).
Local Abbreviation extend:=(binary GExtend).
Local Abbreviation obs:=ArithmeticSourceBetaLeafCases.observations.
Local Ltac get H:=first [exact H|exact (and_left _ _ _ H)|let z:=constr:(and_right _ _ _ H) in get z].
Local Abbreviation ty:=ArithmeticNormalizedProgram.Typing.
Local Abbreviation it:=ArithmeticTermTowerBounds.iterate.
Record room G P Q v n D:=Room {
 source_model:derives G (conditions P);
 target_model:derives G (conditions Q);
 inclusion:derives G (ArithmeticTypedSourceTransfer.includes P Q);
 syntax_paid:derives G (Le (syntax_bound P) v);
 normal_paid:derives G (Le (normal_bound P) v);
 syntax_room:derives G (Le (it 1100 v)(syntax_bound Q));
 normal_room:derives G (Le (it 1100 v)(normal_bound Q));
 depth:derives G (Le n v);
 context_code:derives G (Le D v)}.
Definition available G e a b c r d i k w p wa wc wt wx v q j h u z
 (O:obs G e a b c r d i k w p wa wc wt wx v q j h u z):room G (at_model w)(at_model b) v (p 2)(p 3).
Proof.
 destruct O as [[tr o bg rr da dc dt dx] g L F H K];pose proof (ArithmeticSourceBinderTrip.body_paid tr) as paid;pose proof (ArithmeticSourceBinderTrip.last tr) as last.
 pose (P:=at_model w);assert (M:derives G (conditions P)) by (eapply and_left;do 2 eapply and_right;do 2 eapply and_left;exact paid).
 pose proof (ArithmeticTypedSourceBetaFrame.at_sort G P (p 2)(p 3)(p 5)(p 11) wa M da) as ia.
 pose proof (ArithmeticTypedSourceParallelFunding.beta G 1178 ltac:(lia) e a b c r d i k w p tr o bg) as win.
 pose proof (ArithmeticTypedSourceReadbackWindow.costs _ _ _ _ _ _ (ArithmeticSourceBinderTrip.segment tr) paid last win L) as budget.
 pose proof (ArithmeticTypedSourceImages.typed _ _ _ _ _ _ _ _ _ ia) as ta.
 constructor;[exact M|eapply and_left;do 2 eapply and_right;eapply and_left;exact last|exact (ArithmeticSourceBinderPass.in_last tr)|get budget|get budget| | | |].
 - eapply ArithmeticOrderDeductions.transitive;[do 2 eapply and_right;exact budget|apply ArithmeticTypedModelSyntax.syntax_cover].
 - eapply ArithmeticOrderDeductions.transitive;[do 2 eapply and_right;exact budget|apply ArithmeticTypedModelSyntax.normal_cover].
 - eapply ArithmeticOrderDeductions.transitive;[exact (ArithmeticAuxiliaryTypingConstructors.auxiliary_field _ _ _ ty [p 2;p 3;wa 7;srt (p 11)] 0 ta)|get budget].
 - eapply ArithmeticOrderDeductions.transitive;[exact (ArithmeticAuxiliaryTypingConstructors.auxiliary_field _ _ _ ty [p 2;p 3;wa 7;srt (p 11)] 1 ta)|get budget].
Qed.
Definition bounds G e a b c r d i k w p wa wc wt wx v q j h u z
 (O:obs G e a b c r d i k w p wa wc wt wx v q j h u z):derives G (And (Le u (it 301 v))(Le z (it 301 v))).
Proof. destruct O as [B g L F H K];pose proof (ArithmeticGreedyBoundedEndpoint.from_next _ _ _ _ _ _ _ _ (and_right _ _ _ H)) as h0;pose proof (ArithmeticGreedyBoundedEndpoint.from_next _ _ _ _ _ _ _ _ (and_right _ _ _ K)) as k0;apply and_intro;apply ArithmeticGreedyLocalPrice.endpoint;[exact (and_left _ _ _ h0)|exact (and_left _ _ _ k0)]. Qed.
Local Abbreviation focus:=ArithmeticBinderContextRoom.focus.
Local Abbreviation state:=ArithmeticFusedSpineLength.state.
Theorem start G e a b c r d i k w p wa wc wt wx v q j h u z
 (O:obs G e a b c r d i k w p wa wc wt wx v q j h u z):
 let root:=focus (wt 7)(wc 7) u z in derives G (And (Le root (it 305 v))
 (state v root Zero root (extend (p 3)(wa 7))(p 3))).
Proof.
 pose proof (available _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ O) as limits.
 pose proof (bounds _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ O) as ends.
 destruct limits as [M mq inc sw nw bs bn nn dd];destruct O as [[tr o bg rr da dc dt dx] gr L F H K].
 pose (P:=at_model w).
 pose proof (ArithmeticTypedSourceBetaFrame.at_sort G P (Succ(p 2))(extend (p 3)(wa 7))(p 7)(p 13) wc M dc) as ic.
 pose proof (ArithmeticTypedSourceImageBinders.body_at_classifier _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ M dt ic) as body.
 pose proof (ArithmeticTypedSourceImages.typed _ _ _ _ _ _ _ _ _ body) as t.
 pose (args:=[Succ(p 2);extend (p 3)(wa 7);wt 7;wc 7]).
 assert (price:forall j,derives G (Le (nth j args Zero) v)).
 { intro field;eapply ArithmeticOrderDeductions.transitive;[exact (ArithmeticAuxiliaryTypingConstructors.auxiliary_field _ _ _ ty args field t)|exact nw]. }
 apply and_intro;[apply ArithmeticBinderContextRoom.root_price;[exact (price 2)|exact (price 3)|get ends|get ends]|].
 apply ArithmeticFusedSpineLength.start;[exact (price 1)|exact dd].
Qed.
End ArithmeticSourceBetaCommonRoom.
Print Assumptions ArithmeticSourceBetaCommonRoom.available.
Print Assumptions ArithmeticSourceBetaCommonRoom.start.
