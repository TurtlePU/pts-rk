From Stdlib Require Import Arith.PeanoNat List Bool Lia.
From PTSrk.ExplicitPTS Require Import Framing RAMFrameLanes RAMParents RAMAncestors RAMBinding RankLayout PhysicalHeads
 PRAMScan PRAMProgram PRAMState PRAMRows RadixMachine MachineRun BankLayout RankBlocks.
Import ListNotations.

(** The programs for the edge attributes use only a lane's own parent
    from their left port. Their arbitrary-address reads come from the
    packed opcode/end port. *)
Fixpoint local_left e:=match e with
 |ReadAt LeftBank a=>match a with Lane=>true|_=>false end
 |ReadAt RightBank a|Half a=>local_left a
 |Calc _ a b=>local_left a &&local_left b
 |Select a b c=>local_left a &&local_left b &&local_left c
 |_=>true end.
Lemma local_eval e a b i r: local_left e=true ->a LeftBank i=b LeftBank i ->
 (forall j,a RightBank j=b RightBank j)->eval a i r e=eval b i r e.
Proof.
 induction e;intros L E R;cbn [local_left] in L;cbn [eval];try reflexivity;
 repeat rewrite Bool.andb_true_iff in L.
 - now rewrite IHe by tauto.
 - destruct s;[destruct e;try discriminate;exact E|rewrite IHe by tauto;apply R].
 - rewrite IHe1,IHe2 by tauto;reflexivity.
 - rewrite IHe1,IHe2,IHe3 by tauto;reflexivity.
Qed.
Definition combine n tag stop dst:=concatenate n n tag 0 stop 0 dst.
Lemma combined n a b tag stop dst m : (forall i,m tag i=a i)->(forall i,m stop i=b i)->
 (forall i,n<=i->b i=0)->let c:=combine n tag stop dst in legal_stage (as_stage c m) /\
 forall i,transition c m dst i=packed n a b i.
Proof.
 intros A B O c;destruct (concatenate_effect n n tag 0 stop 0 dst m) as [L [Left [Right _]]];split;[exact L|].
 intros i;destruct (Nat.lt_ge_cases i n) as [I|I];[rewrite packed_left by assumption;rewrite <-A;apply Left;exact I|].
 replace i with (n+(i-n)) by lia;rewrite packed_right;destruct (Nat.lt_ge_cases (i-n) n).
 - rewrite <-B;apply Right;assumption.
 - rewrite O by lia;change dst with (destination c);apply MachineRun.outside;[exact L|change (n+n<=n+(i-n));lia].
Qed.
Definition link_cmd n a p packed dst:=Command n p packed dst (link_code a n).
Lemma links xs a p packedp dst m : RadixMachine.agrees (length xs) (m p) (parents xs) ->
 (forall i,m packedp i=packed (length xs) (tags xs) (ends xs) i)->
 let c:=link_cmd (length xs) a p packedp dst in legal_stage (as_stage c m) /\
 RadixMachine.agrees (length xs) (transition c m dst) (edge_attr a xs).
Proof.
 intros P R c;destruct (command_lane c m ltac:(intros;reflexivity)) as [L D];split;[exact L|];intros i I.
 change (transition c m (destination c) i=edge_attr a xs i);rewrite (D i I).
 pose proof (proj2 (proj1 (RAMAncestors.link_legal xs a) i I)) as S;unfold write_at in S;cbn [link_stage inputs local output] in S;
 change (edge_attr a xs i=snd (execute (link_inputs xs) i initialized (link_code a (length xs)))) in S.
 rewrite S;unfold link_code;cbn [c link_cmd lane_program execute snd].
 apply local_eval;[destruct a;reflexivity|apply P;exact I|apply R].
Qed.
Definition rank_link n p op dst:=Command n p op dst
 (Publish Lane (Select (eqE (ReadAt RightBank (ReadAt LeftBank Lane)) (Const (opcode ePi))) (ReadAt LeftBank Lane) Lane)).
Lemma rank_linked xs p op dst m:RadixMachine.agrees (length xs) (m p) (parents xs)->(forall i,m op i=tags xs i)->
 let c:=rank_link (length xs) p op dst in legal_stage (as_stage c m) /\RadixMachine.agrees (length xs) (transition c m dst) (rank_parent xs).
Proof.
 intros P A c;destruct (command_lane c m ltac:(intros;reflexivity)) as [L D];split;auto;intros i I;
 change (transition c m (destination c) i=rank_parent xs i);rewrite (D i I).
 cbn [c rank_link incoming lane_program execute snd eval eqE calculate left_port right_port banks];rewrite P,A by assumption.
 unfold rank_parent,is_product;destruct (tags xs (parents xs i)=?opcode ePi);reflexivity.
Qed.
Definition cast_link n op dst:=Command (S n) op op dst (Publish Lane
  (Select (eqE (ReadAt LeftBank Lane) (Const (opcode eCast))) (plusE Lane (Const 1)) Lane)).
Lemma cast_linked xs op dst m:(forall i,m op i=tags xs i)->let c:=cast_link (length xs) op dst in
 legal_stage (as_stage c m) /\RadixMachine.agrees (S (length xs)) (transition c m dst) (skip_cast xs).
Proof.
 intros A c;destruct (command_lane c m ltac:(intros;reflexivity)) as [L D];split;auto;intros i I;
 change (transition c m (destination c) i=skip_cast xs i);rewrite (D i I).
 cbn [c cast_link incoming lane_program execute snd eval eqE plusE calculate left_port banks];rewrite A;unfold skip_cast;destruct (tags xs i=?opcode eCast);now rewrite ?Nat.add_1_r.
Qed.
Lemma cast_closed xs i:i<S (length xs)->skip_cast xs i<S (length xs).
Proof.
 intro I;unfold skip_cast;destruct (Nat.lt_ge_cases i (length xs)) as [K|K];[destruct (_=?_);lia|].
 unfold tags;rewrite (proj2 (nth_error_None xs i) K);cbn;lia.
Qed.
Definition jump_cmd n p dst:=Command n p p dst (Publish Lane (ReadAt LeftBank (ReadAt LeftBank Lane))).
Definition sum_cmd n p w dst:=Command n p w dst (Publish Lane (plusE (ReadAt RightBank Lane) (ReadAt RightBank (ReadAt LeftBank Lane)))).
Lemma hop n P r p dst m:RadixMachine.agrees n (m p) (jump P r)->(forall i,i<n->P i<n)->
 let c:=jump_cmd n p dst in legal_stage (as_stage c m) /\RadixMachine.agrees n (transition c m dst) (jump P (S r)).
Proof.
 intros P0 B c;destruct (command_lane c m ltac:(intros;reflexivity)) as [L D];split;auto;
 intros i I;change (transition c m (destination c) i=jump P (S r) i);rewrite (D i I);
 change (m p (m p i)=jump P r (jump P r i));rewrite (P0 i I);apply P0,jump_bound;assumption.
Qed.
Lemma tally n P W r p w dst m:RadixMachine.agrees n (m p) (jump P r)->RadixMachine.agrees n (m w) (total P W r)->
 (forall i,i<n->P i<n)->let c:=sum_cmd n p w dst in legal_stage (as_stage c m) /\RadixMachine.agrees n (transition c m dst) (total P W (S r)).
Proof.
 intros P0 W0 B c;destruct (command_lane c m ltac:(intros;reflexivity)) as [L D];split;auto;
 intros i I;change (transition c m (destination c) i=total P W (S r) i);rewrite (D i I);
 change (m w i+m w (m p i)=total P W r i+total P W r (jump P r i));rewrite (P0 i I),(W0 i I),W0 by (apply jump_bound;assumption);reflexivity.
Qed.
Definition powers n p r:=List.repeat (jump_cmd n p p) r.
Lemma powers_effect n P p r m:RadixMachine.agrees n (m p) P ->(forall i,i<n->P i<n)->
 let cs:=powers n p r in legal_stage (as_stage (jump_cmd n p p) m) /\Forall legal_stage (history cs m) /\
 RadixMachine.agrees n (run cs m p) (jump P r) /\effort cs<=6*n*r /\time cs<=6*r.
Proof.
 intros A B cs;destruct (hop n P 0 p p m A B) as [L _];split;[exact L|];unfold cs,powers;clear cs.
 induction r as [|r [J [V [W T]]]];[split;[constructor|split;[exact A|cbn;lia]]|].
 cbn [repeat];rewrite repeat_cons,run_app,history_app;set (old:=run (repeat (jump_cmd n p p) r) m);fold old in V.
 destruct (hop n P r p p old V B) as [N E];split;[apply Forall_app;split;[exact J|constructor;[exact N|constructor]]|].
 split;[exact E|];pose proof (append_charge (repeat (jump_cmd n p p) r) [jump_cmd n p p]);
  cbn [effort time jump_cmd width lane_program budget expression_bound Nat.add] in H;nia.
Qed.
