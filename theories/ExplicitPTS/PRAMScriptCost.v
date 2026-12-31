From Stdlib Require Import Arith.PeanoNat List Bool Lia.
From PTSrk.ExplicitPTS Require Import NetWords NetBits NetExchange NetControl NetCircuit NetPropagate NetBatch PRAMSourceTape PRAMStencil PRAMGeneratorMachine.
Import ListNotations.
Section Credits.
Context {e:engine}.
Definition reaches (m target:machine e) k:=
 exists d v,path m d v target /\ d<=k /\ v<=k.
Definition executes (p:script) x y:=reaches (@enter e p x) (done y).
Lemma stay x:reaches x x 0.
Proof. exists 0,0;split;[constructor|lia]. Qed.
Lemma take x y:live x->tick x=(y,1)->reaches x y 1.
Proof. intros L T;exists 1,1;split;[eapply step with(w:=1);eauto using path|lia]. Qed.
Lemma weaken x y k j:reaches x y k->k<=j->reaches x y j.
Proof. intros [d [v [? [? ?]]]] ?;exists d,v;split;[assumption|lia]. Qed.
Lemma connect x y z k j:reaches x y k->reaches y z j->reaches x z (k+j).
Proof. intros [d [v [P [D V]]]] [f [u [Q [F U]]]];exists (d+f),(v+u);split;[eapply link;eauto|lia]. Qed.
Lemma enclose x t k wrap:reaches x (done t) k->
 (forall x,live x->live (wrap x))->
 (forall x y w,live x->tick x=(y,w)->tick (wrap x)=(wrap y,w))->
 reaches (wrap x) (wrap (done t)) k.
Proof. intros [d [v [P [D V]]]] A B;exists d,v;split;[apply (running e _ _ _ _ P _ A B)|lia]. Qed.
Ltac together H:=eapply weaken;[exact H|lia].
Ltac next_to target_state:=eapply connect with (y:=target_state);[apply take;[exact I|reflexivity]|].
Ltac enclose_it H wrap:=exact (enclose _ _ _ wrap H ltac:(intros;exact I) ltac:(frame_tick wrap)).
Lemma seq p q x y z k j:executes p x y k->executes q y z j->executes (compose p q) x z (2+k+j).
Proof. intros P Q;unfold executes in *;eapply weaken.
 - next_to (@then_do e q (@enter e p x));eapply connect;[enclose_it P (@then_do e q)|].
   next_to (@enter e q y);exact Q.
 - lia.
Qed.
Lemma parallel p q x y t u k j:executes p x t k->executes q y u j->
 executes (both p q) (Cell x y) (Cell t u) (3+k+j).
Proof. intros P Q;unfold executes in *;eapply weaken.
 - next_to (@pair_rhs e q y (@enter e p x));eapply connect;[enclose_it P (@pair_rhs e q y)|].
   next_to (@pair_lhs e t (@enter e q y));eapply connect;[enclose_it Q (@pair_lhs e t)|].
   apply take;[exact I|reflexivity].
 - lia.
Qed.
Lemma native_code p x y d v:NetCircuit.runs (Begin p x) d v y->executes (native p) x y (2+Nat.max d v).
Proof. intro P;exists (2+d),(2+v);split;[eapply step with(w:=1);[exact I|reflexivity|now apply native_path]|lia]. Qed.
Lemma operation op x y d v:external_path e (start e op x) d v y->executes (external op) x y (2+Nat.max d v).
Proof. intro P;exists (2+d),(2+v);split;[eapply step with(w:=1);[exact I|reflexivity|now apply external_runs]|lia]. Qed.
Lemma identity x:executes (native(Op Identity)) x x 3.
Proof. together (native_code _ _ _ _ _ (primitive Identity x 0 0 x (NetCircuit.done x))). Qed.
Lemma duplicate x:copyable x->executes (native(Op Copy)) x (Cell x x) (4+3*agents x).
Proof. intro C;destruct(joined_copy _ C) as [d [v [T [D V]]]];pose proof(height_size _ C).
 eapply weaken;[eapply native_code;eapply op_external;[reflexivity|exact T|reflexivity]|lia]. Qed.
Lemma discard x:copyable x->reaches (erase x) (done Nil) (4+3*agents x).
Proof. intro C;destruct(keep_after_erase _ Nil C) as [d [v [T [D V]]]].
 exists (3+d),(3+v);split;[apply native_path;eapply op_external;[reflexivity|exact T|reflexivity]|lia]. Qed.
Lemma project_left x y:copyable y->executes (native(Op Left)) (Cell x y) x (6+3*agents y).
Proof. intro C;destruct(keep_after_erase _ x C) as [d [v [T [D V]]]].
 eapply weaken;[eapply native_code;eapply op_external;[reflexivity|eapply job;[reflexivity|exact T]|reflexivity]|lia]. Qed.
Lemma project_right x y:copyable x->executes (native(Op Right)) (Cell x y) y (6+3*agents x).
Proof. intro C;destruct(keep_after_erase _ y C) as [d [v [T [D V]]]].
 eapply weaken;[eapply native_code;eapply op_external;[reflexivity|eapply job;[reflexivity|exact T]|reflexivity]|lia]. Qed.
Lemma replace_cost x t:copyable x->reaches (@replace_by e t (erase x)) (done t) (5+3*agents x).
Proof. intro C;eapply weaken.
 - eapply connect;[enclose_it (discard _ C) (@replace_by e t)|apply take;[exact I|reflexivity]].
 - lia.
Qed.
Lemma fixed_tree x t:copyable x->executes (literal t) x t (6+3*agents x).
Proof. intro C;eapply weaken;[next_to (@replace_by e t (erase x));now apply replace_cost|lia]. Qed.
Definition fork a b:=compose (native(Op Copy)) (both a b).
Lemma fan a b x y z k j:copyable x->executes a x y k->executes b x z j->
 executes (fork a b) x (Cell y z) (9+3*agents x+k+j).
Proof. intros C A B;eapply weaken;[exact (seq _ _ _ _ _ _ _ (duplicate _ C) (parallel _ _ _ _ _ _ _ _ A B))|lia]. Qed.
Lemma copyable_chain xs:Forall copyable xs->copyable (chain xs).
Proof. induction 1;cbn [chain];auto using copyable. Qed.
Lemma nth_copy xs i:Forall copyable xs->copyable (nth i xs Nil).
Proof. intro F;revert i;induction F;intros [];cbn;auto using copyable. Qed.
Lemma lookup i xs:Forall copyable xs->executes (select i) (chain xs) (nth i xs Nil) (12*agents(chain xs)).
Proof. intro F;revert i;induction F as [|x xs X Xs IH];intros i.
 - destruct i;unfold executes. all: eapply weaken;[eapply connect;[apply take;[exact I|reflexivity]|apply take;[exact I|reflexivity]]|cbn;lia].
 - destruct i as [|i];cbn [chain nth];unfold executes;eapply weaken.
   + next_to (@seek e 0 (Cell x (chain xs)));next_to (@replace_by e x (erase (chain xs)));apply replace_cost,copyable_chain;exact Xs.
   + cbn [agents];lia.
   + next_to (@seek e (S i) (Cell x (chain xs)));next_to (@then_do e (select i) (@replace_by e (chain xs) (erase x))).
     eapply connect;[enclose_it (replace_cost x (chain xs) X) (@then_do e (select i))|].
     next_to (@enter e (select i) (chain xs));apply IH.
   + cbn [agents];lia.
Qed.
End Credits.
