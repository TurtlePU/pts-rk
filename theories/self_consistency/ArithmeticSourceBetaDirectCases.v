(** Apply the selected-history beta proof to the child packets supplied by the
    original window. All three existential child witnesses are chosen here. *)
From Stdlib Require Import Lists.List.
From PTSrk.SelfConsistency Require Import ElementaryArithmeticSyntax ElementaryArithmetic ArithmeticLogicalDeductions ArithmeticFormulaActions
 ArithmeticBoundedQuantifierBlocks ArithmeticQuantifierBlocks ArithmeticHereditaryNormalSetup ArithmeticSourceLocations
 ArithmeticSourcePremiseInduction ArithmeticSourceModelWitnesses ArithmeticSourceBinderTrip ArithmeticSourceBinderDomain ArithmeticSourceBetaChildren
 ArithmeticTypedSourceBinderPackets ArithmeticTypedSourcePackets ArithmeticSourceBetaWindow ArithmeticSourceBetaSelection ArithmeticTypedSourceImages ArithmeticTypedSourceBetaDispatch ArithmeticSourceEqualityPackets ArithmeticSourceBetaDirect.
Module ArithmeticSourceBetaDirectCases.
Import ListNotations ElementaryArithmeticSyntax.ElementaryArithmeticSyntax ElementaryArithmetic.ElementaryArithmetic ArithmeticLogicalDeductions.ArithmeticLogicalDeductions
 ArithmeticFormulaActions.ArithmeticFormulaActions ArithmeticSourceLocations.ArithmeticSourceLocations ArithmeticHereditaryNormalSetup.ArithmeticHereditaryNormalSetup.
Local Abbreviation fs:=(nat->term).
Local Abbreviation rn:=rename_term.
Local Abbreviation act:=ArithmeticSourcePremiseInduction.acted.
Local Abbreviation mv:=ArithmeticSourceModelWitnesses.extends.
Local Abbreviation trip:=ArithmeticSourceBinderTrip.trip.
Local Abbreviation origin:=ArithmeticSourceBetaWindow.origin.
Local Abbreviation basis:=ArithmeticSourceBinderDomain.basis.
Local Abbreviation raw:=ArithmeticSourceBetaChildren.raw.
Local Abbreviation args:=ArithmeticSourceBetaChildren.params.
Local Abbreviation domain:=ArithmeticTypedSourceBetaDispatch.domain.
Local Abbreviation cod:=ArithmeticTypedSourceBetaDispatch.cod.
Local Abbreviation body:=ArithmeticTypedSourceBetaDispatch.body.
Local Abbreviation arg:=ArithmeticTypedSourceBetaDispatch.argument.
Local Abbreviation packet:=ArithmeticTypedSourceImages.packet.
Local Abbreviation answer:=ArithmeticSourceBetaDirect.answer.
Local Abbreviation ext:=ArithmeticTypedSourceBinderPackets.ext.
Local Abbreviation sort:=ArithmeticTypedSourcePackets.sort.
Local Abbreviation complete:=ArithmeticSourceBetaSelection.endpoints.
Definition open_packet G P n D t A B (H:derives G (packet P n D t A))
 (go:forall J f w,mv G J f->derives J (ArithmeticSourceEqualityPackets.left_point (rename_parameters f P)(rn f n)(rn f D)(rn f t)(rn f A) w)->
 derives J (rename_formula f B)):derives G B.
Proof. eapply ArithmeticBoundedQuantifierBlocks.eliminate;[|exact H];unfold ArithmeticQuantifierBlocks.raise;
 eapply (go _ (fun i=>8+i) Var);[apply ArithmeticSourceModelWitnesses.under_block|apply here]. Defined.
Section Inputs.
Context (rich:bool) (end_proof:ArithmeticSourceBetaSelection.endpoints_with rich).
Local Abbreviation guard:=ArithmeticSourceBetaSelection.guard.
Local Ltac move_fact m H rule:=let h:=fresh in pose proof (m _ H) as h;rewrite rule in h;rewrite ?at_model_rename,?ArithmeticSourceBinderDomain.ext_rename,?ArithmeticSourceBinderDomain.sort_rename in h;exact h.
Local Ltac move_domain m H:=let h:=fresh in pose proof (m _ H) as h;unfold domain,ArithmeticSourceEqualityPackets.left_point in h;
 rewrite ArithmeticTypedSourceImages.point_rename,at_model_rename,ArithmeticSourceBinderDomain.sort_rename in h;exact h.
Local Ltac lift_base m tr o b r a:=first [eapply ArithmeticSourceBinderTrip.act;[exact m|exact tr]|move_fact m o ArithmeticSourceBetaWindow.origin_rename|
 move_fact m b ArithmeticSourceBinderDomain.basis_rename|move_fact m r ArithmeticSourceBetaChildren.raw_rename|move_domain m a].
Definition with_arg G (e:fs) a b c r d i k w (p wa wc wt:fs) (Tr:trip G e a b d i k w)
 (O:derives G (origin e a b c r d p)) (BG:derives G (basis false e a d p)) (R:derives G (raw e d p))
 (A:derives G (domain (at_model w)(args p) wa)) (C:derives G (cod (at_model w)(args p) wa wc)) (T:derives G (body (at_model w)(args p) wa wt))
 (X:derives G (packet (at_model w)(p 2)(p 3)(p 17)(p 5))) (extra:derives G (guard rich e c p)):derives G (answer (at_model b) p).
Proof.
 eapply open_packet;[exact X|];intros J f wx m hx;rewrite ArithmeticSourceBetaDirect.answer_ren,at_model_rename;rewrite at_model_rename in hx.
 eapply (ArithmeticSourceBetaSelection.select_with rich);[|move_fact m extra ArithmeticSourceBetaSelection.guard_ren|exact end_proof].
 eapply (ArithmeticSourceBetaSelection.Basis J (act f e)(moved f a)(moved f b)(rn f c)(rn f r)(rn f d)(moved f i)(moved f k)(moved f w)(act f p)(act f wa)(act f wc)(act f wt) wx);
 first [lift_base m Tr O BG R A|move_fact m C ArithmeticTypedSourceBetaDispatch.cod_rename|move_fact m T ArithmeticTypedSourceBetaDispatch.body_rename|exact hx].
Defined.
Definition with_body G (e:fs) a b c r d i k w (p wa wc:fs) (Tr:trip G e a b d i k w)
 (O:derives G (origin e a b c r d p)) (BG:derives G (basis false e a d p)) (R:derives G (raw e d p))
 (A:derives G (domain (at_model w)(args p) wa)) (C:derives G (cod (at_model w)(args p) wa wc))
 (T:derives G (packet (at_model w)(Succ(p 2))(ext (p 3)(wa 7))(p 9)(p 7)))
 (X:derives G (packet (at_model w)(p 2)(p 3)(p 17)(p 5))) (extra:derives G (guard rich e c p)):derives G (answer (at_model b) p).
Proof.
 eapply open_packet;[exact T|];intros J f wt m ht;rewrite ArithmeticSourceBetaDirect.answer_ren,at_model_rename;rewrite at_model_rename,ArithmeticSourceBinderDomain.ext_rename in ht.
 eapply (with_arg J (act f e)(moved f a)(moved f b)(rn f c)(rn f r)(rn f d)(moved f i)(moved f k)(moved f w)(act f p)(act f wa)(act f wc) wt);
 first [lift_base m Tr O BG R A|move_fact m C ArithmeticTypedSourceBetaDispatch.cod_rename|exact ht|move_fact m X ArithmeticTypedSourceImages.packet_rename|move_fact m extra ArithmeticSourceBetaSelection.guard_ren].
Defined.
Definition with_cod G (e:fs) a b c r d i k w (p wa:fs) (Tr:trip G e a b d i k w)
 (O:derives G (origin e a b c r d p)) (BG:derives G (basis false e a d p)) (R:derives G (raw e d p))
 (A:derives G (domain (at_model w)(args p) wa)) (C:derives G (packet (at_model w)(Succ(p 2))(ext (p 3)(wa 7))(p 7)(sort(p 13))))
 (T:derives G (packet (at_model w)(Succ(p 2))(ext (p 3)(wa 7))(p 9)(p 7)))
 (X:derives G (packet (at_model w)(p 2)(p 3)(p 17)(p 5))) (extra:derives G (guard rich e c p)):derives G (answer (at_model b) p).
Proof.
 eapply open_packet;[exact C|];intros J f wc m hc;rewrite ArithmeticSourceBetaDirect.answer_ren,at_model_rename;rewrite at_model_rename,ArithmeticSourceBinderDomain.ext_rename,ArithmeticSourceBinderDomain.sort_rename in hc.
 eapply (with_body J (act f e)(moved f a)(moved f b)(rn f c)(rn f r)(rn f d)(moved f i)(moved f k)(moved f w)(act f p)(act f wa) wc);
 first [lift_base m Tr O BG R A|exact hc|move_fact m T ArithmeticTypedSourceImages.packet_rename|move_fact m X ArithmeticTypedSourceImages.packet_rename|move_fact m extra ArithmeticSourceBetaSelection.guard_ren].
Defined.
Local Ltac get H:=first [exact (and_left _ _ _ H)|let R:=constr:(and_right _ _ _ H) in get R].
Theorem run_with G e a b c r d i k w p (Tr:trip G e a b d i k w)
 (O:derives G (origin e a b c r d p)) (BG:derives G (basis false e a d p)) (R:derives G (raw e d p)) (extra:derives G (guard rich e c p)):derives G (answer (at_model b) p).
Proof.
 apply (ArithmeticSourceBetaChildren.open_inputs _ _ _ _ _ _ _ _ _ Tr BG R);intros J f wa m H;rewrite ArithmeticSourceBetaDirect.answer_ren,at_model_rename.
 eapply (with_cod J (act f e)(moved f a)(moved f b)(rn f c)(rn f r)(rn f d)(moved f i)(moved f k)(moved f w)(act f p) wa);
 first [eapply ArithmeticSourceBinderTrip.act;[exact m|exact Tr]|move_fact m O ArithmeticSourceBetaWindow.origin_rename|move_fact m BG ArithmeticSourceBinderDomain.basis_rename|move_fact m R ArithmeticSourceBetaChildren.raw_rename|move_fact m extra ArithmeticSourceBetaSelection.guard_ren|get H].
Qed.
End Inputs.
Definition run (T:complete) G e a b c r d i k w p (Tr:trip G e a b d i k w)
 (O:derives G (origin e a b c r d p)) (BG:derives G (basis false e a d p)) (R:derives G (raw e d p)):derives G (answer (at_model b) p):=
 run_with false (ArithmeticSourceBetaSelection.without_guard T) G e a b c r d i k w p Tr O BG R (eq_reflexivity _ _).
End ArithmeticSourceBetaDirectCases.
Print Assumptions ArithmeticSourceBetaDirectCases.run.
