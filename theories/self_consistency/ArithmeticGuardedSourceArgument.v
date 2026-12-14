(** A literal beta endpoint with a nonlambda or grade-zero operand, for an
    arbitrary body and both of the source rule's actual terminal digits. *)
From Stdlib Require Import Lists.List Lia.
From PTSrk.SelfConsistency Require Import StructuralCodes ElementaryArithmeticSyntax ElementaryArithmetic ArithmeticLogicalDeductions ArithmeticOrderDeductions ArithmeticDiscreteOrder
 ArithmeticCheckerProgram ArithmeticCheckerFacts ArithmeticNormalizedProgram ArithmeticHereditaryNormalSyntax ArithmeticHereditaryNormalSetup ArithmeticTypedEnvironmentSyntax ArithmeticCheckerProgram ArithmeticPairDeductions ArithmeticCallBounds
 ArithmeticGuardedPriceTemplate ArithmeticGuardedArgumentPrice ArithmeticGuardedSourceReserve ArithmeticGuardedArgumentEndpoint ArithmeticGuardedArgumentSelection ArithmeticGuardedArgumentWorker
 ArithmeticSourceModelWitnesses ArithmeticSourceBetaSelection ArithmeticSourceBetaLeafCases ArithmeticSourceBetaCommonRoom ArithmeticSourceLocations ArithmeticSourceTypedEndpoint ArithmeticTypedModelSyntax ArithmeticTermTowerBounds
 ArithmeticSourceStageUse ArithmeticSourceBinderTrip ArithmeticTypedSourceBetaFrame ArithmeticTypedSourceImageBinders ArithmeticTypedSourceImages ArithmeticTypedSourceParallelContractum.
Module ArithmeticGuardedSourceArgument.
Import ListNotations StructuralCodes ElementaryArithmeticSyntax.ElementaryArithmeticSyntax ElementaryArithmetic.ElementaryArithmetic ArithmeticLogicalDeductions.ArithmeticLogicalDeductions
 ArithmeticOrderDeductions.ArithmeticOrderDeductions ArithmeticCheckerProgram.ArithmeticCheckerProgram ArithmeticHereditaryNormalSetup.ArithmeticHereditaryNormalSetup ArithmeticSourceLocations.ArithmeticSourceLocations.
Local Abbreviation ti:=ArithmeticTypedEnvironmentSyntax.typing.
Local Abbreviation nm:=ArithmeticHereditaryNormalSyntax.normal.
Local Abbreviation lam:=ArithmeticTypedEnvironmentSyntax.lambda.
Local Abbreviation it:=ArithmeticTermTowerBounds.iterate.
Local Abbreviation xt:=(binary GExtend).
Local Abbreviation srt:=(unary TSort).
Local Abbreviation inp:=ArithmeticGuardedArgumentEndpoint.input.
Local Abbreviation endpt:=ArithmeticSourceTypedEndpoint.typed.
Local Abbreviation obs:=ArithmeticSourceBetaLeafCases.observations.
Local Abbreviation fields:=ArithmeticGuardedPriceTemplate.fields.
Local Abbreviation sz:=ArithmeticGuardedArgumentSelection.size.
Local Ltac get H:=first [exact H|exact (and_left _ _ _ H)|let z:=constr:(and_right _ _ _ H) in get z].
Local Ltac near H:=first [get H|let z:=constr:(and_left _ _ _ H) in get z|let z:=constr:(and_right _ _ _ H) in near z].
Definition term_bound G P n t (F:derives G (nm P n t)):derives G (Le t (normal_bound P)).
Proof. apply ArithmeticDiscreteOrder.reflects;exact (ArithmeticCheckerFacts.field_bound G (normal_table P)(Succ(normal_bound P))(ArithmeticNormalizedProgram.slot ArithmeticNormalizedProgram.Normal) [n;t] 1 F). Qed.
Definition fields_bound G P n D A t C U c a av v (I:derives G (inp P n D A U a av t C c))(S0:derives G (Le (syntax_bound P) v))(N:derives G (Le (normal_bound P) v)):
 forall i,derives G (Le (fields P n D A t C U c i) v).
Proof.
 assert (U0:derives G (ti P n D U A)) by (near I).
 assert (T:derives G (ti P (Succ n)(xt D A) C (srt c))) by (near I).
 pose (cb:=fun i=>ArithmeticDiscreteOrder.reflects _ _ _ (ArithmeticCheckerFacts.field_bound G (normal_table P)(Succ(normal_bound P))(ArithmeticNormalizedProgram.slot ArithmeticNormalizedProgram.Typing) [Succ n;xt D A;C;srt c] i T)).
 pose (ub:=fun i=>ArithmeticDiscreteOrder.reflects _ _ _ (ArithmeticCheckerFacts.field_bound G (normal_table P)(Succ(normal_bound P))(ArithmeticNormalizedProgram.slot ArithmeticNormalizedProgram.Typing) [n;D;U;A] i U0)).
 intros [|[|[|[|[|[|[|[|[|i]]]]]]]]];cbn [fields nth].
 - exact S0.
 - exact N.
 - eapply transitive;[exact (ub 0)|exact N].
 - eapply transitive;[exact (ub 1)|exact N].
 - eapply transitive;[exact (ub 3)|exact N].
 - eapply transitive;[exact (term_bound G P (Succ n) t ltac:(near I))|exact N].
 - eapply transitive;[exact (term_bound G P (Succ n) C ltac:(near I))|exact N].
 - eapply transitive;[exact (ub 2)|exact N].
 - eapply transitive;[apply ArithmeticCallBounds.forget_successor,ArithmeticPairDeductions.right_bound|eapply transitive;[exact (cb 3)|exact N]].
 - destruct i;apply zero.
Qed.
Definition funded G b k v (S0:derives G (Le (it k v)(seed b))):derives G (ArithmeticGuardedArgumentSelection.funded (at_model b)(it k v)).
Proof. apply and_intro;[eapply transitive;[exact S0|apply ArithmeticTypedModelSyntax.syntax_cover]|apply and_intro;[exact S0|eapply transitive;[exact S0|apply ArithmeticTypedModelSyntax.normal_cover]]]. Qed.
Definition origin_input G e a b c r d i k w p wa wc wt wx
 (B:ArithmeticSourceBetaSelection.basis G e a b c r d i k w p wa wc wt wx)(M:derives G (conditions (at_model w)))
 (Guard:derives G (Imp (lam (wx 7))(Le (p 12) Zero))):derives G (inp (at_model w)(p 2)(p 3)(wa 7)(wx 7)(p 11)(p 12)(wt 7)(wc 7)(p 13)).
Proof.
 destruct B as [tr o bg rr da cod bod op].
 pose (P:=at_model w);pose (n:=p 2);pose (D:=p 3).
 pose proof (ArithmeticTypedSourceBetaFrame.at_sort G P n D (p 5)(p 11) wa M da) as ia.
 pose proof (ArithmeticTypedSourceBetaFrame.at_sort G P (Succ n)(xt D (wa 7))(p 7)(p 13) wc M cod) as ic.
 pose proof (ArithmeticTypedSourceImageBinders.body_at_classifier _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ M bod ic) as it0.
 pose proof (ArithmeticTypedSourceImageBinders.body_at_classifier _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ M op ia) as ix.
unfold inp,ArithmeticGuardedArgumentWorker.result;repeat first [exact Guard|
 solve [eapply ArithmeticTypedSourceImages.typed;first [exact ia|exact ic|exact it0|exact ix]]|
 solve [eapply ArithmeticTypedSourceImages.normal_value;first [exact ia|exact ic|exact it0|exact ix]]|
 solve [eapply (ArithmeticSourceStageUse.original G e w);[get bg|exact (ArithmeticSourceBinderTrip.body_paid tr)|get bg]]|apply and_intro].
Qed.
Theorem beta_model G e a b c r d i k w p wa wc wt wx v q j h u z X
 (O:obs G e a b c r d i k w p wa wc wt wx v q j h u z)(Guard:derives G (Imp (lam (wx 7))(Le (p 12) Zero)))
 (use:forall J f N,ArithmeticSourceModelWitnesses.extends G J f->derives J (conditions N)->
 derives J (endpt N (rename_term f (p 2))(rename_term f (p 3))(rename_term f u)(rename_term f z)(rename_term f (p 13)))->derives J (rename_formula f X)):derives G X.
Proof. destruct (ArithmeticSourceBetaCommonRoom.available _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ O) as [M dest incl sx no rs rn nd dc].
 destruct O as [B guard last frame subject classifier].
 exact (ArithmeticGuardedArgumentSelection.select G (at_model w)(ArithmeticTypedSourceParallelContractum.shared v q) (p 2)(p 3)(wa 7)(wx 7)(p 11)(p 12)(wt 7)(wc 7)(p 13) j h (p 12) u z X M (ArithmeticTypedSourceParallelContractum.shared_model _ _ _ frame)
 (origin_input _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ B M Guard)(and_right _ _ _ subject)(and_right _ _ _ classifier) use).
Qed.
Definition price G P n D A t C U c a av v (I:derives G (inp P n D A U a av t C c))(S0:derives G (Le (syntax_bound P) v))(N:derives G (Le (normal_bound P) v)):
 derives G (Le (sz P n D A t C U c)(it 4781 v)).
Proof. pose proof (ArithmeticGuardedPriceTemplate.bound G P n D A t C U c v (fields_bound _ _ _ _ _ _ _ _ _ _ _ _ I S0 N)) as h;rewrite ArithmeticGuardedArgumentPrice.height_quote in h;exact h. Qed.
Theorem beta G e a b c r d i k w p wa wc wt wx v q j h u z
 (O:obs G e a b c r d i k w p wa wc wt wx v q j h u z)
 (Guard:derives G (Imp (lam (wx 7))(Le (p 12) Zero))):derives G (endpt (at_model b)(p 2)(p 3) u z (p 13)).
Proof.
 destruct (ArithmeticSourceBetaCommonRoom.available _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ O) as [M dest incl sx no rs rn nd dc].
 pose proof (ArithmeticGuardedSourceReserve.beta_seed 4781 ltac:(apply PeanoNat.Nat.leb_le;vm_compute;reflexivity) _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ O) as pay.
 destruct O as [B guard last frame subject classifier].
 pose proof (origin_input _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ B M Guard) as I.
 pose proof (price _ _ _ _ _ _ _ _ _ _ _ _ I sx no) as cap.
 eapply ArithmeticGuardedArgumentSelection.at_destination;[exact M|exact dest|exact (ArithmeticTypedSourceParallelContractum.shared_model _ _ _ frame)| |exact I|exact (and_right _ _ _ subject)|exact (and_right _ _ _ classifier)].
 pose proof (funded G b 4781 v pay) as paid;apply and_intro;[|apply and_intro];eapply transitive;[exact cap|get paid|exact cap|get paid|exact cap|get paid].
Qed.
End ArithmeticGuardedSourceArgument.
Print Assumptions ArithmeticGuardedSourceArgument.beta_model.
Print Assumptions ArithmeticGuardedSourceArgument.beta.
