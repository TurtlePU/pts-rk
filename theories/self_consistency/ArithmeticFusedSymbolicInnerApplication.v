(** If an original variable-headed application itself becomes a callee,
    its first root beta used the saved source lambda. Recover the copy of
    that lambda's literal body and the entire remaining route to the outer
    call, including the common history of its actual argument. *)
From Stdlib Require Import Lists.List.
From PTSrk.SelfConsistency Require Import StructuralCodes ElementaryArithmeticSyntax ElementaryArithmetic
 ArithmeticCallSyntax ArithmeticArgumentPruning ArithmeticSourceModelWitnesses ArithmeticSuperdevelopmentSubstitutionInduction ArithmeticRankedSubstitutionFrame
 ArithmeticRankStampBudget ArithmeticOccurrenceRouteObservers ArithmeticOccurrenceCopyCarrier ArithmeticSharedOccurrenceRoutes ArithmeticLiftedPassProgram
 ArithmeticLogicalDeductions ArithmeticEquality ArithmeticOrderDeductions ArithmeticDiscreteOrder ArithmeticSuccessorDeductions
 ArithmeticAdditionCancellation ArithmeticFactTransport ArithmeticPairDeductions ArithmeticCheckerProgram ArithmeticBinaryConstructors
 ArithmeticRankedRedexProgram ArithmeticRankedRedexCases ArithmeticRankStampWitness ArithmeticSelectedStampWitness ArithmeticSelectedStampLeaves
 ArithmeticSelectedLambdaComparison ArithmeticLambdaGradeDecoration ArithmeticApplicationGradeDecoration ArithmeticOriginalApplicationOccurrences
 ArithmeticOccurrenceRouteLive ArithmeticOccurrenceRoutes ArithmeticOccurrenceRouteBudget ArithmeticOccurrenceRouteSteps ArithmeticOccurrenceCopyDescent
 ArithmeticOccurrenceVariableAction ArithmeticOccurrenceRouteInduction ArithmeticApplicationRouteSplitSyntax ArithmeticSingletonActionWord ArithmeticTypedApplicationRoute
 ArithmeticTypedVariableRoute ArithmeticFirstApplicationReturn ArithmeticLiftedPassStorage ArithmeticLiftedPassConstructors ArithmeticSharedApplicationReturn ArithmeticFusedSymbolicVariableReturn.
Module ArithmeticFusedSymbolicInnerApplication.
Import ListNotations StructuralCodes ElementaryArithmeticSyntax.ElementaryArithmeticSyntax ElementaryArithmetic.ElementaryArithmetic
 ArithmeticEquality.ArithmeticEquality ArithmeticLogicalDeductions.ArithmeticLogicalDeductions ArithmeticOrderDeductions.ArithmeticOrderDeductions
 ArithmeticCheckerProgram.ArithmeticCheckerProgram ArithmeticBinaryConstructors.ArithmeticBinaryConstructors
 ArithmeticSelectedStampWitness.ArithmeticSelectedStampWitness.
Local Abbreviation fs := (nat -> term).
Local Abbreviation lam := (binary TLam).
Local Abbreviation var := (unary TVar).
Local Abbreviation bind := ArithmeticRankedRedexProgram.binder_stamp.
Local Abbreviation mark := ArithmeticLambdaGradeDecoration.marked.
Local Abbreviation share := ArithmeticSharedApplicationReturn.shared.
Local Abbreviation orig := ArithmeticOriginalApplicationOccurrences.origin.
Local Abbreviation live := ArithmeticOccurrenceRouteLive.live.
Local Abbreviation box := ArithmeticOccurrenceRouteSteps.copy_tables.
Local Abbreviation number := ArithmeticOccurrenceVariableAction.num.
Local Abbreviation cp := ArithmeticOccurrenceCopyDescent.move.
Local Abbreviation state := ArithmeticTypedApplicationRoute.state.
Local Abbreviation fallen := ArithmeticApplicationRouteSplitSyntax.fallen.
Local Abbreviation code := ArithmeticOccurrenceRoutes.code.
Local Abbreviation width := ArithmeticOccurrenceRouteBudget.width.
Local Abbreviation rank := ArithmeticRankedRedexCases.entry.
Local Abbreviation model := ArithmeticRankedRedexCases.model_at.
Local Abbreviation src := ArithmeticSelectedLambdaComparison.source.
Local Ltac get H := first [exact H|exact (and_left _ _ _ H)|let V:=constr:(and_right _ _ _ H) in get V].
Definition returned (q s:fs) z c k body r x xl n d w m u a :=
 And (number (box q) c k)
 (And (cp (box q) Zero (s 8)(s 10) body r (s 12)(s 13))
 (And (live q z (Succ(s 18)) w (Succ n) x xl n (s 8)(s 10))
 (And (Le (s 20) d) (And (Le (Succ(s 18)) d) (live q z (s 20) Zero n (s 12)(s 13) m u a))))).
Definition change_word G q z d w w' n t l m u a (E:derives G (Eq w w'))
 (P:derives G (live q z d w n t l m u a)):derives G (live q z d w' n t l m u a).
Proof.
 apply and_intro;[eapply left_equality;[apply successor;exact E|get P]|apply and_intro;[get P|apply and_intro;[get P|]]].
 eapply ArithmeticFactTransport.transport;[|do 3 eapply and_right;exact P];repeat first [split|exact tt|apply eq_reflexivity|exact E].
Defined.
Definition depth G q z d w n n' t l m m' u a (N:derives G (Eq n n')) (M:derives G (Eq m m'))
 (P:derives G (live q z d w n t l m u a)):derives G (live q z d w n' t l m' u a).
Proof.
 pose (O:=ArithmeticTypedVariableRoute.change_source G q z d w n t l n' t l m u a N (eq_reflexivity _ _)(eq_reflexivity _ _) P).
 exact (ArithmeticFirstApplicationReturn.current G q z d w n' t l m u a m' u a M (eq_reflexivity _ _)(eq_reflexivity _ _) O).
Defined.
Theorem at_event G X p q o z H n D c x T v k E A body g i j l h r v0 s d w m u a
 (ready:derives G (ArithmeticSelectedStampLeaves.ready X))
 (shared:derives G (share p q o z (ArithmeticRankStampWitness.carrier(obs X)) H))
 (passes:derives G (ArithmeticLiftedPassConstructors.tables(ArithmeticLiftedPassStorage.fields p)))
 (source:derives G (orig X (Succ n) D (var c) x T v))
 (callee:derives G (mark X n E A body g i j l h r v0))
 (cost:derives G (Le d H))(small:derives G (Le(Succ w)(Exp(width z))))
 (word:derives G (Eq w(code k (lam A body)(bind g i l r))))
 (event:derives G (fallen (state p q z H (Succ n)(var c)x v) d w m u a s)):
 derives G (returned q s z c k body r x (v 12) n d w m u a).
Proof.
 pose (head:=and_left _ _ _ event).
 pose (digits:=and_left _ _ _ (and_right _ _ _ event)).
 pose (cut:=ArithmeticSingletonActionWord.suffix G (width z)(Succ(s 18))(s 19)(s 20)(s 21)d w digits
   (ArithmeticSuccessorDeductions.successor_monotone _ _ _ (zero G (s 18))) small).
 pose (oldword:=symmetry _ _ _ (and_right _ _ _ cut)).
 assert (paid:derives G (Le (Succ(s 18)) d)).
 { eapply right_equality;[apply symmetry;eapply and_left;exact digits|apply ArithmeticAdditionCancellation.extend_right]. }
 assert (srcmodel:derives G (model (src X))) by (unfold src,model;get ready).
 assert (ranked:derives G (rank (src X) Zero n (lam A body)(bind g i l r) g (Succ Zero)))
 by (eapply and_left;eapply and_right;eapply and_left;eapply and_left;exact callee).
 pose (original:=and_right _ _ _ (and_right _ _ _ source)).
 assert (operand:derives G (payload X (Succ n) D (var c)(v 9)(v 10)(v 11))) by get original.
 pose (selected:=ArithmeticFusedSymbolicVariableReturn.at_lambda G X p q o z H n D c (v 10)(v 9)(v 11) (src X) n
   (lam A body)(bind g i l r) g (Succ Zero) (Succ(s 18))(s 19) k (s 0)(lam(s 7)(s 11))(bind(s 14)(s 15)(s 16)(s 17))(s 7)(s 11)
   shared passes operand srcmodel ranked (transitive _ _ _ _ paid cost)
   (left_equality _ _ _ _ (successor _ _ _ (and_right _ _ _ cut)) small)
   (transitivity _ _ _ _ oldword word) ltac:(get head) (eq_reflexivity _ _)).
 pose (actual:=and_right _ _ _ selected).
 pose (same:=and_right _ _ _ actual).
 pose (body_eq:=binary_second _ _ _ _ _ _ (and_left _ _ _ same)).
 pose (stamp_eq:=ArithmeticPairDeductions.second _ _ _ _ _ (ArithmeticPairDeductions.second _ _ _ _ _ (and_right _ _ _ same))).
 pose (copy:=ArithmeticTypedApplicationRoute.replay_copy G X p q o z H (Succ n)(var c)x v s shared head).
 apply and_intro;[eapply and_left;exact selected|apply and_intro].
 - apply and_intro;[eapply ArithmeticFactTransport.transport;[|eapply and_left;exact copy]|eapply ArithmeticFactTransport.transport;[|eapply and_right;exact copy]];
   repeat first [split|exact tt|apply eq_reflexivity|exact body_eq|exact stamp_eq].
 - apply and_intro;[|apply and_intro;[get event|apply and_intro;[exact paid|]]].
   + eapply (change_word _ _ _ _ (s 19));[exact oldword|].
     eapply depth;[apply eq_reflexivity|eapply and_left;exact actual|get head].
   + eapply (change_word _ _ _ _ (s 21));[eapply and_left;exact cut|].
     eapply depth;[eapply and_left;exact actual|apply eq_reflexivity|get event].
Qed.
Local Abbreviation rn := rename_term.
Local Abbreviation rs := ArithmeticSuperdevelopmentSubstitutionInduction.ren.
Local Abbreviation ext := ArithmeticSourceModelWitnesses.extends.
Lemma shared_ren X p q o z H f : rename_formula f (share p q o z (ArithmeticRankStampWitness.carrier(obs X)) H)=
 share (rs f p)(rs f q)(rs f o)(rn f z)(ArithmeticRankStampWitness.carrier(obs (ren f X)))(rn f H).
Proof.
 unfold share,ArithmeticSharedOccurrenceRoutes.available,ArithmeticOccurrenceRouteLive.funds,ArithmeticOccurrenceRoutes.tables,
  ArithmeticOccurrenceRouteBudget.reserve;cbn [rename_formula];rewrite ArithmeticOccurrenceRoutes.model_ren,!ArithmeticOccurrenceCopyCarrier.includes_ren.
 unfold ArithmeticOccurrenceCopyCarrier.includes,ArithmeticOccurrenceCopyDescent.models,ArithmeticSharedApplicationReturn.observers,
  ArithmeticOccurrenceCopyCarrier.fields,ArithmeticLiftedPassStorage.fields,rs,ArithmeticRankStampWitness.carrier.
 cbn beta iota;rewrite ArithmeticRankedSubstitutionFrame.carrier_rename,ArithmeticLiftedPassStorage.size_ren,ArithmeticLiftedPassStorage.bound_ren.
 unfold ArithmeticOccurrenceRouteBudget.whole,ArithmeticOccurrenceRoutes.query,ArithmeticOccurrenceRouteBudget.cells;
 repeat first [rewrite ArithmeticCallSyntax.invoke_rename|rewrite ArithmeticOccurrenceRouteLive.width_ren|progress cbn [rename_term map]];reflexivity.
Qed.
Theorem at_lambda G X p q o z H n D c x T v k E A body g i j l h r v0 d w m u a B t goal
 (ready:derives G (ArithmeticSelectedStampLeaves.ready X))
 (shared:derives G (share p q o z (ArithmeticRankStampWitness.carrier(obs X)) H))
 (passes:derives G (ArithmeticLiftedPassConstructors.tables(ArithmeticLiftedPassStorage.fields p)))
 (source:derives G (orig X (Succ n) D (var c) x T v))
 (callee:derives G (mark X n E A body g i j l h r v0))
 (cost:derives G (Le d H))(small:derives G (Le(Succ w)(Exp(width z))))
 (word:derives G (Eq w(code k (lam A body)(bind g i l r))))
 (path:derives G (live q z d w (Succ n)(binary TApp (var c) x)(ArithmeticRankedRedexProgram.app_stamp(v 5)(v 10)(v 12)) m u a))
 (exposed:derives G (Eq u (lam B t)))
 (go:forall K f s,ext G K f->
   derives K (returned (rs f q) s (rn f z)(rn f c)(rn f k)(rn f body)(rn f r)(rn f x)(rn f(v 12))(rn f n)
      (rn f d)(rn f w)(rn f m)(rn f u)(rn f a))->derives K (rename_formula f goal)):derives G goal.
Proof.
 pose (branch:=ArithmeticTypedApplicationRoute.at_lambda G X p q o z H (Succ n) D (var c)x T v d w m u a B t shared passes source cost path exposed).
 eapply (ArithmeticApplicationRouteSplitSyntax.open_branch G true (state p q z H (Succ n)(var c)x v) d w m u a);[exact branch|].
 intros K f s mv bound event;eapply (go K f s mv).
 pose proof (mv _ shared) as S0;rewrite shared_ren in S0.
 pose proof (mv _ passes) as tab;unfold ArithmeticLiftedPassConstructors.tables,ArithmeticLiftedPassStorage.fields in tab;rewrite ArithmeticLiftedPassProgram.model_ren in tab;cbn [rename_term] in tab;rewrite ArithmeticLiftedPassStorage.size_ren,ArithmeticLiftedPassStorage.bound_ren in tab.
 pose proof (mv _ source) as original;rewrite ArithmeticOriginalApplicationOccurrences.origin_ren,ArithmeticArgumentPruning.unary_rename in original.
 pose proof (mv _ callee) as old;unfold mark in old;cbn [rename_formula] in old;rewrite !payload_ren,!binary_rename in old;unfold bind in old;rewrite !ArithmeticCallSyntax.pair_rename in old.
 pose proof (mv _ word) as digit;unfold code,bind in digit;cbn [rename_formula rename_term] in digit;rewrite ArithmeticCallSyntax.invoke_rename in digit;cbn [map] in digit;rewrite binary_rename,!ArithmeticCallSyntax.pair_rename in digit.
 pose proof (mv _ small) as sm;cbn [rename_formula rename_term] in sm;rewrite ArithmeticOccurrenceRouteLive.width_ren in sm.
 pose proof (mv _ ready) as M;rewrite ArithmeticSelectedStampLeaves.ready_ren in M.
 eapply (at_event K (ren f X)(rs f p)(rs f q)(rs f o)(rn f z)(rn f H)(rn f n)(rn f D)(rn f c)(rn f x)(rn f T)(rs f v)(rn f k)(rn f E)(rn f A)(rn f body)(rn f g)(rn f i)(rn f j)(rn f l)(rn f h)(rn f r)(rn f v0) s);
 [exact M|exact S0|exact tab|exact original|exact old|exact (mv _ cost)|exact sm|exact digit|].
 change (derives K (ArithmeticApplicationRouteSplitSyntax.body true (rs f (state p q z H (Succ n)(var c)x v))(rn f d)(rn f w)(rn f m)(rn f u)(rn f a) s)) in event.
 rewrite (ArithmeticApplicationRouteSplitSyntax.body_ext true _ (state (rs f p)(rs f q)(rn f z)(rn f H)(Succ(rn f n))(var(rn f c))(rn f x)(rs f v)) _ _ _ _ _ _ s) in event.
 - exact event.
 - intro ii;destruct ii as [|[|[|[|[|[|[|[|[|[|[|[|[|[|[|[|[|[|[|[|[|[|ii]]]]]]]]]]]]]]]]]]]]]].
   all: unfold rs,state,ArithmeticLiftedPassStorage.fields;cbn beta iota.
   12: apply ArithmeticLiftedPassStorage.bound_ren.
   15: rewrite binary_rename,ArithmeticArgumentPruning.unary_rename;reflexivity.
   15: unfold ArithmeticRankedRedexProgram.app_stamp;rewrite !ArithmeticCallSyntax.pair_rename;reflexivity.
   15: apply ArithmeticArgumentPruning.unary_rename.
   all: reflexivity.
 - intros;reflexivity.
Qed.
End ArithmeticFusedSymbolicInnerApplication.
Print Assumptions ArithmeticFusedSymbolicInnerApplication.at_lambda.
