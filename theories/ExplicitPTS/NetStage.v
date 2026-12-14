From Stdlib Require Import Arith.PeanoNat List Bool Lia.
From PTSrk.ExplicitPTS Require Import NetWords NetBits NetExchange NetAdd NetALU NetControl NetPropagate NetCompare NetBatch NetGates NetCircuit NetCost NetAccess NetEnv NetMemory NetVector NetProgram.
From PTSrk.ExplicitPTS Require Import Routing SortingNetwork.
From PTSrk.ExplicitPTS Require PRAMProgram VectorMachine.
Import ListNotations.

Definition identifiers {h} (t:bank (list bool) h) path := bmap homebits (tag false path t).
Lemma enumerate_trace h (t:bank (list bool) h) w : bounded_bits w t -> forall path,h+length path<=w ->
  exists d v,trace(Job EnumerateBank (encode stream t)[stream path])d v [encode stream(identifiers t path)] /\
  d<=(h+1)*(3*(w+1)+6) /\ v+3*(w+1)+6<=(3*(w+1)+6)*2^(S h).
Proof.
  induction t as [x|h l L r R];intros B path P.
  - specialize(B 0 ltac:(cbn;lia));cbn [read] in B;destruct(stream_size x) as [C A].
    destruct(keep_after_erase _ (Leaf(stream path)) C) as [d [v [T [D V]]]].
    eexists;eexists;split;[eapply job;[reflexivity|exact T]|cbn [Nat.pow];lia].
  - destruct(L ltac:(intros i I;specialize(B i ltac:(rewrite Nat.pow_succ_r';lia));now rewrite read_l in B by lia) (false::path) ltac:(cbn [length];lia)) as [dl [vl [Tl [Dl Vl]]]].
    destruct(R ltac:(intros i I;specialize(B (i+2^h) ltac:(rewrite Nat.pow_succ_r';lia));now rewrite read_r in B) (true::path) ltac:(cbn [length];lia)) as [dr [vr [Tr [Dr Vr]]]].
    destruct(stream_size path) as [C A];pose proof(height_size _ C);destruct(joined_copy _ C) as [dc [vc [Cp [Dc Vc]]]].
    destruct(join_trace Fork1 _ _ _ _ Tl _ _ _ _ _ Tr eq_refl) as [dj [J D]].
    eexists;eexists;split;[eapply job;[reflexivity|];eapply wait_trace;[exact Cp|reflexivity|exact J]|].
    rewrite (Nat.pow_succ_r' 2 (S h));split;nia.
Qed.
Lemma identifier_values h (t:bank (list bool) h) i : i<2^h ->number(read(identifiers t [])i)=i /\ length(read(identifiers t [])i)=h.
Proof. intro I;unfold identifiers;rewrite bmap_read;destruct (tag_lane t false [] i I) as [bs [L [N E]]];rewrite E;cbn [homebits number length] in *;lia. Qed.
Lemma credit_enumerate h w (t:bank (list bool) h) : h<=w ->bounded_bits w t ->
  executes h w (Op LaneNumbers)(encode stream t)(encode stream(identifiers t [])).
Proof. intros H W;destruct(enumerate_trace h t w W [] ltac:(cbn;lia)) as [d [v [T [D V]]]].
  eapply charge;[eapply op_external;[reflexivity|exact T|reflexivity]|unfold unit_span;lia|unfold unit_work;lia].
Qed.
Definition bank_input {h} (m:PRAMProgram.source->bank(list bool)h)(def:PRAMProgram.source->list bool):=
  chain [encode stream(m PRAMProgram.LeftBank);encode stream(m PRAMProgram.RightBank);stream(def PRAMProgram.LeftBank);stream(def PRAMProgram.RightBank)].
Definition initialize {h} (m:PRAMProgram.source->bank(list bool)h)(def:PRAMProgram.source->list bool) :=
  Env h m def (identifiers (m PRAMProgram.LeftBank) []) (fun _=>bmap(fun _=>[])(m PRAMProgram.LeftBank)).
Definition zero_register := Seq(project 0)(Op(BroadcastWord [])).
Definition initialize_code:=pack_fields [project 0;project 1;project 2;project 3;Seq(project 0)(Op LaneNumbers);
  zero_register;zero_register;zero_register;zero_register;zero_register].
Lemma initial_width h w m d : h<=w->(forall src,bounded_bits w(m src))->(forall src,length(d src)<=w)->
  env_width w (@initialize h m d).
Proof. intros H M D;split;[exact M|split;[exact D|split]].
  - intros i I;destruct(identifier_values _ (m PRAMProgram.LeftBank) i I) as [_ L];unfold initialize;cbn [lane_ids];lia.
  - intros r i I;cbn [initialize registers];rewrite bmap_read;cbn;lia.
Qed.
Lemma initial_values h m d : represents (@initialize h m d) (fun src=>VectorMachine.lookup (bmap number (m src))(number(d src))) (fun _=>PRAMProgram.initialized).
Proof. split;[reflexivity|split;[intros i I;apply(identifier_values _ _ _ I)|intros r i I;cbn [initialize registers];now rewrite bmap_read]]. Qed.
Lemma initial_runs h w m d : h<=w->(forall src,bounded_bits w(m src))->(forall src,length(d src)<=w)->
  executes h w initialize_code (@bank_input h m d)(storage(initialize m d)).
Proof.
  intros H M D;set (xs:=[encode stream(m PRAMProgram.LeftBank);encode stream(m PRAMProgram.RightBank);stream(d PRAMProgram.LeftBank);stream(d PRAMProgram.RightBank)]).
  assert (F:fits_wire h w(chain xs)).
  { assert (C:Forall (compact h w) xs) by (unfold xs;repeat apply Forall_cons;auto using Forall_nil,physical_words,physical_word).
    destruct(list_size h w xs C) as [E [L A]];change (length xs) with 4 in *;unfold fits_wire,wire_depth,wire_size.
    assert (0<2^h) by (pose proof(Nat.pow_nonzero 2 h ltac:(lia));lia);split;[exact E|split;[lia|nia]]. }
  assert (Proj:forall i,i<4->executes h w (project i)(chain xs)(nth i xs Nil)) by (intros;apply select_field;auto).
  assert (Ids:executes h w (Seq(project 0)(Op LaneNumbers))(chain xs)(encode stream(identifiers (m PRAMProgram.LeftBank) []))) by
    (eapply credit_seq;[exact(Proj 0 ltac:(lia))|apply credit_enumerate;auto]).
  assert (Z:executes h w zero_register (chain xs)(encode stream(bmap (fun _=>[]) (m PRAMProgram.LeftBank)))) by
    (eapply credit_seq;[exact(Proj 0 ltac:(lia))|apply credit_const;[cbn;lia|auto]]).
  apply pack_runs;[exact F|]. change (bank_input m d) with (chain xs).
  repeat apply Forall2_cons;first [exact Ids|exact Z|exact(Proj 0 ltac:(lia))|exact(Proj 1 ltac:(lia))|exact(Proj 2 ltac:(lia))|exact(Proj 3 ltac:(lia))|constructor].
Qed.
Definition run_stage w n p :=Seq initialize_code(stage_code w n p).
Theorem simulate_stage h w (m:PRAMProgram.source->bank(list bool)h) def n p output :
  let mem:=fun src=>VectorMachine.lookup(bmap number(m src))(number(def src)) in
  h<w->n<=2^h->(forall src,bounded_bits w(m src))->(forall src,length(def src)<=w)->
  (forall i,i<2^h->program_width w mem i PRAMProgram.initialized p)->
  PRAMProgram.legal_stage(PRAMProgram.Stage n mem p output)->exists out:bank(list bool) h,
    executes h w (run_stage w n p)(bank_input m def)(encode stream out) /\ bounded_bits w out /\
    forall i,i<2^h->number(read out i)=if i<?n then output i else 0.
Proof.
  intros mem H N M D B L;destruct(stage_exact h w n mem p output (initialize m def) H N (initial_width h w m def ltac:(lia) M D) (initial_values _ _ _) B L) as [out [O Q]].
  exists out;split;[eapply credit_seq;[eapply initial_runs;eauto;lia|exact O]|exact Q].
Qed.
