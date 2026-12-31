From Stdlib Require Import Arith.PeanoNat List Bool Lia.
From PTSrk.ExplicitPTS Require Import NetWords NetBits NetExchange NetControl NetCircuit NetBatch NetVector PRAMSourceTape PRAMStencil PRAMGeneratorMachine PRAMScriptCost.
Import ListNotations.
Section Assembly.
Context {e:engine}.
Local Notation run:=(@executes e).
Local Notation travel:=(@reaches e).
Ltac walk target_state:=eapply connect with (y:=target_state);[apply take;[exact I|reflexivity]|].
Lemma leaf_gather x y back:copyable x->x<>Nil->(forall a b,x<>Cell a b)->
 travel (@gather e x y back) (@restore e back y) (6+3*agents x).
Proof. intros C N P;eapply weaken.
 - eapply connect with(y:=recover back y (erase x)).
   + apply take;[exact I|destruct x;try(exfalso;apply N;reflexivity);try(exfalso;eapply P;reflexivity);reflexivity].
   + eapply connect;[exact (enclose _ _ _ (@recover e back y) (discard x C) ltac:(intros;exact I) ltac:(frame_tick (@recover e back y)))|].
     apply take;[exact I|reflexivity].
 - lia.
Qed.
Lemma gather_into x:copyable x->forall y back z k,
 travel (@restore e back (concat x y)) (done z) k->
 travel (@gather e x y back) (done z) (10*agents x+k).
Proof. induction 1 as [| |b t C IH|t C IH|l r Cl IHl Cr IHr|l r Cl IHl Cr IHr];intros y back z k T.
 - eapply weaken;[walk (@restore e back y);exact T|cbn;lia].
 - eapply weaken;[eapply connect;[apply leaf_gather;[constructor|discriminate|discriminate]|exact T]|cbn;lia].
 - eapply weaken;[eapply connect;[apply leaf_gather;[now constructor|discriminate|discriminate]|exact T]|cbn [agents];lia].
 - eapply weaken;[eapply connect;[apply leaf_gather;[now constructor|discriminate|discriminate]|exact T]|cbn [agents];lia].
 - eapply weaken;[eapply connect;[apply leaf_gather;[now constructor|discriminate|discriminate]|exact T]|cbn [agents];lia].
 - eapply weaken;[walk (@gather e r y (Cell l back));eapply IHr;walk (@restore e back (Cell l (concat r y)));exact T|cbn [agents];lia].
Qed.
Lemma join_trees x y:copyable x->run append (Cell x y) (concat x y) (2+10*agents x).
Proof. intro C;eapply weaken;[walk (@gather e x y Nil);apply gather_into;[exact C|apply take;[exact I|reflexivity]]|lia]. Qed.
Lemma zero_choice a b x y k:run a x y k->run (choice a b) (Cell Nil x) y (2+k).
Proof. intro A;unfold executes in *;eapply weaken;[walk (@inspect e a b Nil x);walk (@enter e a x);exact A|lia]. Qed.
Lemma positive_choice a b t x y k:copyable t->t<>Nil->run b x y k->
 run (choice a b) (Cell t x) y (8+3*agents t+k).
Proof. intros C N B;eapply weaken.
 - walk (@inspect e a b t x).
   eapply connect with(y:=then_do b (@replace_by e x (erase t))).
   + apply take;[exact I|destruct t;try contradiction;reflexivity].
   + eapply connect;[exact (enclose _ _ _ (@then_do e b) (replace_cost t x C) ltac:(intros;exact I) ltac:(frame_tick (@then_do e b)))|].
     walk (@enter e b x);exact B.
 - lia.
Qed.
Lemma port_copy n:copyable(port_node n).
Proof. induction n;cbn;auto using copyable. Qed.
Lemma number_copy n:copyable(nat_word n).
Proof. apply stream_size. Qed.
Lemma number_positive n:0<n->nat_word n<>Nil.
Proof. unfold nat_word;pose proof(numeral_value n);destruct(numeral n);cbn in *;[lia|discriminate]. Qed.
Lemma iterate_from p count:forall (state:nat->tree) i k,
 (forall j,i<=j<i+count->run p (state j) (state (S j)) k)->
 travel (@PRAMGeneratorMachine.repeat e p (port_node count) (state i)) (done (state (i+count))) (1+count*(k+2)).
Proof. induction count;intros state i k B.
 - rewrite Nat.add_0_r;apply take;[exact I|reflexivity].
 - replace (i+S count) with (S i+count) by lia.
   eapply weaken.
   + walk (@counted e p (port_node count) (@enter e p (state i))).
     eapply connect;[exact (enclose _ _ _ (@counted e p (port_node count)) (B i ltac:(lia))
       ltac:(intros;exact I) ltac:(frame_tick (@counted e p (port_node count))))|].
     walk (@PRAMGeneratorMachine.repeat e p (port_node count) (state (S i)));apply IHcount;intros j J;apply B;lia.
   + rewrite Nat.mul_succ_l;lia.
Qed.
Lemma iterate_array p (state:nat->tree) count k:
 (forall j,j<count->run p (state j) (state(S j)) k)->
 run (iterate p) (Cell (port_node count) (state 0)) (state count) (2+count*(k+2)).
Proof. intro B;eapply weaken;[walk (@PRAMGeneratorMachine.repeat e p (port_node count) (state 0));
 apply (iterate_from p count state 0 k);intros;apply B;lia|lia]. Qed.
End Assembly.
