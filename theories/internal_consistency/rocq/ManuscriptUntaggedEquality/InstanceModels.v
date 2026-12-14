(** Apply a projected codomain equality to one erased operand. All four
    signed tables use the same raw substitution service. *)
From Stdlib Require Import List Lia.
From ManuscriptUntaggedEquality Require StageAllocation StageModels StagePrices ProjectionPrices Instantiation Sites Family StagePacket.
From ManuscriptUntaggedErasure Require ChurchScope.
From ManuscriptArithmeticTyping Require TypingProgram.
From ManuscriptSourceSix Require SignedApplication ChurchCongruence.
From ManuscriptArithmeticPass Require Workspace.
From ManuscriptObservationCost Require Import BoundedWalk.
From ManuscriptRoundPropagation Require Supply.
From PTSrk.SelfConsistency Require Import ArithmeticTermTowerBounds.
Import ListNotations ArithmeticTreeCodes.ArithmeticTreeCodes ElementaryArithmeticSyntax.ElementaryArithmeticSyntax ElementaryArithmetic.ElementaryArithmetic
 ArithmeticCheckerProgram.ArithmeticCheckerProgram ArithmeticCheckerFacts.ArithmeticCheckerFacts
 ArithmeticOrderDeductions.ArithmeticOrderDeductions ArithmeticLogicalDeductions.ArithmeticLogicalDeductions.
Local Abbreviation it:=ArithmeticTermTowerBounds.iterate.
Local Abbreviation dummy:=TypingProgram.dummy.
Local Abbreviation scope W R n t:=(fact R(Succ W)Scope[n;t]).
Local Abbreviation cut W R w b t:=(fact R(Succ W)Substitute[Zero;w;b;t]).

Definition levels i:=match i with 0=>0|1=>1536|2=>3072|_=>3744 end.
Definition group G z R H:=StageAllocation.group G z 2048 R 4 levels H.
Lemma argument G full A w (fits:derives G(Le w A)):
 derives G(Le(ProjectionPrices.charge full A w)(it(StagePrices.levels full)A)).
Proof.
 pose(s:=fun i:nat=>match i with 0=>A|_=>w end).
 assert(small:forall i,derives G(Le(s i)A))by(intros [|i];[apply reflexive|exact fits]).
 pose proof(ArithmeticTermTowerBounds.expression_bound(ProjectionPrices.charge full(Var 0)(Var 1))G s A small)as D.
 rewrite ProjectionPrices.charge_sub in D.
 eapply transitive;[exact D|apply ArithmeticTermTowerBounds.height_monotone;destruct full;abstract(vm_compute;lia)].
Qed.
Lemma final_room G z:derives G(Le(Instantiation.limit(Add(it 2048 z)(it 3072 z)))(it 3744 z)).
Proof.
 pose(sum:=ArithmeticTermTowerBounds.sum_bound G _ _ _
  (ArithmeticTermTowerBounds.height_monotone 2048 3072 ltac:(vm_compute;lia) G z)(reflexive G(it 3072 z))).
 eapply transitive;[apply(ArithmeticTermTowerBounds.monotone 640);exact sum|].
 exact(StagePrices.advance G 3072 3744 642 z ltac:(vm_compute;lia)).
Qed.
Lemma annotation G z R n (raw:derives G(model(it 2048 z)R(Succ(it 2048 z))))(depth:derives G(Le n z)):
 derives G(scope(it 2048 z)R n dummy).
Proof.
 pose(B:=it 256 z).
 assert(room:derives G(Le(Workspace.price B)(it 2048 z)))by(apply StagePrices.advance;vm_compute;lia).
 eapply(ChurchScope.numeral_sort G B _ R raw room n (nc 2)(numeral 2)).
 - exact(transitive _ _ _ _ depth(ArithmeticTermTowerBounds.increasing 256 G z)).
 - exact(Workspace.pay G dummy (fun _=>z)z ltac:(vm_compute;lia)(fun _=>reflexive G z)).
 - exact(ChurchScope.digit G B _ _ raw room 2 ltac:(lia)).
Qed.
Theorem instantiate G z R H n w s t x y b (tables:group G z R H)
 (depth:derives G(Le n z))(fits:derives G(Le w z))
 (arg:derives G(scope(it 2048 z)R n w))(left:derives G(scope(it 2048 z)R(Succ n)s))
 (right:derives G(scope(it 2048 z)R(Succ n)t))
 (lc:derives G(cut(it 2048 z)R w s x))(rc:derives G(cut(it 2048 z)R w t y))
 (path:derives G(Sites.answer z(H 0)b(Succ n)s t)):
 derives G(Sites.answer(it 3744 z)(H 3)(it 3744 z)n x y).
Proof.
 pose(raw:=StageModels.raw_model _ _ _ _ _ _ tables).
 pose(six:=StageModels.members _ _ _ _ _ _ tables).
 pose(wide:=transitive _ _ _ _ fits(ArithmeticTermTowerBounds.increasing 1536 G z)).
 eapply(Instantiation.instantiate G z(H 0)(it 1536 z)(H 1)(it 3072 z)(H 2)(it 3744 z)(H 3)
   (it 2048 z)R n w s t x y b).
 - exact(snd(six 0 ltac:(lia))).
 - exact(snd(six 1 ltac:(lia))).
 - exact(snd(six 2 ltac:(lia))).
 - exact(snd(six 3 ltac:(lia))).
 - exact raw.
 - exact(StagePrices.paid G false StagePrices.binder 0 2048 z ltac:(vm_compute;lia)).
 - exact(StagePrices.local_price G true StagePrices.binder z).
 - exact(transitive _ _ _ _ (argument G false _ _ wide)(StagePrices.advance G 1536 2048 512 z ltac:(lia))).
 - exact(transitive _ _ _ _ (argument G true _ _ wide)(StagePrices.advance G 1536 3072 1536 z ltac:(lia))).
 - apply ArithmeticTermTowerBounds.height_monotone;vm_compute;lia.
 - exact(final_room G z).
 - exact(annotation G z R n raw depth).
 - exact arg.
 - exact left.
 - exact right.
 - exact lc.
 - exact rc.
 - exact path.
Qed.
Print Assumptions instantiate.

Lemma stored G z i (bound:i<=3744):derives G(Le(Supply.price(it i z))(it 3752 z)).
Proof.
 pose(pay:=ArithmeticTermTowerBounds.expression_bound(Supply.price(Var 0))G(fun _=>it i z)
  (it 3744 z)(fun _=>ArithmeticTermTowerBounds.height_monotone _ _ bound G z)).
 exact(transitive _ _ _ _ pay(StagePrices.advance G 3744 3752
  (ArithmeticTermTowerBounds.height(Supply.price(Var 0)))z ltac:(vm_compute;lia))).
Qed.
Theorem packet G e z n x y
 (step:forall J f R H, mv G J f -> group J (rename_term f z) R H ->
   derives J(Family.family(act f e)(it 3744(rename_term f z))(H 3)(it 3744(rename_term f z))
    (rename_term f n)(rename_term f x)(rename_term f y))):
 derives G(StagePacket.packet e(it 3752 z)n x y).
Proof.
 eapply(StageAllocation.open_at G z 2048 4 levels);intros J f m R H tables.
 rewrite StagePacket.packet_ren,ArithmeticTermTowerBounds.iterate_rename.
 pose(v:=rename_term f z). pose(state:=fun i=>nth i[it 2048 v;R;it 3744 v;H 3]Zero).
 apply(StagePacket.put J _ state).
 - intros [|[|[|[|i]]]] bound;try lia;cbn[state nth].
   + apply ArithmeticTermTowerBounds.height_monotone;vm_compute;lia.
   + eapply transitive;[exact(StageModels.raw_bound _ _ _ _ _ _ tables)|apply stored;vm_compute;lia].
   + apply ArithmeticTermTowerBounds.height_monotone;vm_compute;lia.
   + eapply transitive;[exact(fst(StageModels.members _ _ _ _ _ _ tables 3 ltac:(lia)))|apply stored;vm_compute;lia].
 - apply and_intro;[exact(StageModels.raw_model _ _ _ _ _ _ tables)|].
   apply and_intro;[exact(snd(StageModels.members _ _ _ _ _ _ tables 3 ltac:(lia)))|exact(step _ _ _ _ m tables)].
Qed.
Theorem after_projection G z:derives G(Le(it 3752(it ProjectionPrices.storage z))(it 16384 z)).
Proof. apply StagePrices.advance;vm_compute;lia. Qed.
Print Assumptions packet.
Print Assumptions after_projection.
