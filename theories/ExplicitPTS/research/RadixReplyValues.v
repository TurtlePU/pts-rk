From Stdlib Require Import Arith.PeanoNat Lists.List Bool.Bool Lia.
From PTSrk.ExplicitPTS.research Require Import RadixPartition RadixScan RadixReplyMachine RadixReplyController RadixReplyCollect.
Import ListNotations.
Set Implicit Arguments.
Local Ltac left_side expr := match goal with |- _ = ?rhs => change (expr = rhs) end.

Definition peek (v:option bits):tag:=option_map (hd false) v.
Definition drop (v:option bits):option bits:=option_map (@tl bool) v.
Fixpoint local (ps:list field)(x:lane)(donor:option bits):lane:=match ps with
 |[]=>x | p::rest=>local rest (receive p (peek donor)(pull p x)) (drop donor) end.
Fixpoint evaluated ps (prev:option bits)(xs:list lane):list lane:=match xs with
 |[]=>[] |x::tl=>local ps x prev::evaluated ps (if writing x then Some(remaining x) else prev) tl end.

Lemma pull_write p x:writing(pull p x)=writing x.
Proof. unfold pull;destruct(sample p x);reflexivity. Qed.
Lemma received_write p v x:writing(receive p v x)=writing x.
Proof. destruct x as [[|] ok prior left right],p;reflexivity. Qed.
Lemma writer_pulls p x:writing x=true -> pull p x=taken x.
Proof. intro W;unfold pull,sample;destruct p;now rewrite ?W. Qed.
Lemma step_evaluated p xs ps : forall src,
 evaluated ps (drop src)(stream p (peek src) xs)=evaluated (p::ps) src xs.
Proof.
 induction xs as [|x xs IH];intro src;[reflexivity|]. cbn [stream evaluated local];f_equal.
 rewrite received_write,pull_write. unfold donated;rewrite pull_write.
 destruct (writing x) eqn:W.
 - rewrite writer_pulls by exact W.
   assert (I:receive p (peek src)(taken x)=taken x) by (unfold receive;cbn [writing taken];now rewrite W).
   rewrite I. left_side (evaluated ps (drop(Some(remaining x))) (stream p (peek(Some(remaining x))) xs)).
   apply IH.
 - destruct src;apply IH.
Qed.
Lemma no_steps xs : forall src,evaluated [] src xs=xs.
Proof. induction xs;intro;cbn;congruence. Qed.
Lemma final_items ps t:items(final ps t)=evaluated ps None (items t).
Proof.
 revert t;induction ps as [|p ps IH];intro t;[symmetry;apply no_steps|].
 left_side (items(final ps (sweep p t))). rewrite IH. unfold sweep;rewrite full_sweep;apply (step_evaluated _ _ _ None).
Qed.

Fixpoint same_bits (xs ys:bits):bool:=match xs,ys with [],[]=>true|x::xs,y::ys=>Bool.eqb x y && same_bits xs ys|_,_=>false end.
Lemma same_bits_cons x xs y ys:same_bits (x::xs)(y::ys)=Bool.eqb x y && same_bits xs ys.
Proof. reflexivity. Qed.
Definition retain ok (bs:bits):=map (andb ok) bs.
Lemma add_data bs ok h acc : forall prior,
 local(repeat Datum (length bs))(Cell false ok prior h acc)(Some bs)=
 Cell false ok (if bs then prior else false) h (rev(retain ok bs)++acc).
Proof.
 revert acc;induction bs as [|b bs IH];intros acc prior;[reflexivity|].
 cbn [length repeat local];left_side (local (repeat Datum(length bs))(Cell false ok false h ((ok && b)::acc))(Some bs)).
 rewrite IH;unfold retain;cbn [map rev];rewrite <-app_assoc;destruct bs;reflexivity.
Qed.
Lemma absent_data n h acc : forall prior,
 local(repeat Datum n)(Cell false false prior h acc) None =
 Cell false false (if n then prior else false) h (repeat false n++acc).
Proof.
 revert acc;induction n;intros acc prior;[reflexivity|]. cbn [repeat local].
 left_side (local (repeat Datum n)(Cell false false false h (false::acc)) None);rewrite IHn.
 assert (repeat false n++false::acc=false::repeat false n++acc).
 { clear -n acc;induction n;cbn;congruence. }
 rewrite H;destruct n;reflexivity.
Qed.
Lemma check_present qs ds ps h word acc : length qs=length ds ->
 forall ok prior,local (repeat Address(length qs)++ps)(Cell false ok prior (qs++h) acc)(Some(ds++word)) =
 local ps (Cell false (ok && same_bits qs ds) (if qs then prior else false) h acc)(Some word).
Proof.
 revert ds;induction qs as [|a qs IH];intros [|b ds] Len ok prior;try discriminate.
 - cbn [same_bits];now rewrite andb_true_r.
 - cbn [length repeat List.app local]. left_side (local (repeat Address(length qs)++ps)
      (Cell false (ok && Bool.eqb a b) false (qs++h) acc)(Some(ds++word))).
   rewrite IH by (cbn in Len;lia). rewrite same_bits_cons,andb_assoc;destruct qs;reflexivity.
Qed.
Lemma check_absent qs ps h acc : forall prior,
 local(repeat Address(length qs)++ps)(Cell false false prior (qs++h) acc) None =
 local ps (Cell false false (if qs then prior else false) h acc) None.
Proof. induction qs;intro prior;[reflexivity|].
 cbn [length repeat List.app local]. left_side (local(repeat Address(length qs)++ps)(Cell false false false(qs++h)acc)None).
 rewrite IHqs;destruct qs;reflexivity.
Qed.
Lemma writer_state ps x : forall v,writing x=true ->
 writing(local ps x v)=true /\ remaining(local ps x v)=skipn(length ps)(remaining x) /\ answer(local ps x v)=answer x.
Proof.
 revert x;induction ps as [|p ps IH];intros x v W;[cbn;auto|].
 cbn [local];rewrite writer_pulls by exact W.
 assert (T:receive p (peek v)(taken x)=taken x) by (unfold receive;cbn [writing taken];now rewrite W).
 rewrite T. specialize(IH (taken x)(drop v) W);destruct IH as [Y [R V]].
 split;[exact Y|];split;[rewrite R;destruct (remaining x)eqn:C;cbn [length skipn taken remaining];rewrite C;now rewrite ?skipn_nil|exact V].
Qed.
Definition phases aw vw := repeat Address (S aw)++repeat Datum vw.
Definition write_raw cmp value:raw:=(true,false::cmp++rev value).
Definition ask_raw cmp home:raw:=(false,false::cmp++home).
Definition payload vw(ok:bool)(v:bits):bits:=ok::(if ok then v else repeat false vw).
Lemma retain_true xs:retain true xs=xs.
Proof. unfold retain;induction xs;cbn;congruence. Qed.
Lemma retain_false xs:retain false xs=repeat false(length xs).
Proof. unfold retain;induction xs;cbn;congruence. Qed.
Lemma reverse_zeros n:rev(repeat false n)=repeat false n.
Proof. induction n;cbn;[reflexivity|];rewrite IHn;symmetry;apply repeat_cons. Qed.
Lemma present_reply cmp address home value aw vw :
 length cmp=aw->length address=aw->length value=vw->
 let lane:=local(phases aw vw)(opened(ask_raw cmp home))(Some(false::address++rev value)) in
 writing lane=false /\ reply lane=(home,payload vw (same_bits cmp address) value).
Proof.
 intros C A V lane;subst aw vw;unfold lane,phases,ask_raw,opened;cbn [fst snd].
 pose proof (check_present (false::cmp) (false::address) (repeat Datum(length value)) home (rev value) [] ltac:(cbn;lia) true false) as E.
   change ((false::cmp)++home) with (false::cmp++home) in E. change ((false::address)++rev value) with (false::address++rev value) in E. change (length(false::cmp)) with (S(length cmp)) in E. rewrite E.
 rewrite same_bits_cons;cbn [andb Bool.eqb].
 pose proof (add_data (rev value) (same_bits cmp address) home [] false) as D. rewrite length_rev in D. rewrite D. cbn [writing reply remaining valid answer].
 destruct(same_bits cmp address);cbn [payload];
 rewrite ?retain_true,?retain_false,?rev_involutive,?reverse_zeros,?length_rev,?app_nil_r;auto.


Qed.
Lemma absent_reply cmp home aw vw : length cmp=aw ->
 let lane:=local(phases aw vw)(opened(ask_raw cmp home))None in
 writing lane=false /\ reply lane=(home,payload vw false []).
Proof.
 intro C;subst aw;cbn zeta;unfold phases;cbn [length repeat List.app local opened ask_raw fst snd].
 change (writing(local(repeat Address(length cmp)++repeat Datum vw)(Cell false false false(cmp++home)[])None)=false /\
   reply(local(repeat Address(length cmp)++repeat Datum vw)(Cell false false false(cmp++home)[])None)=(home,payload vw false [])).
 rewrite check_absent,absent_data;cbn [writing reply remaining valid answer payload];rewrite app_nil_r;auto.
Qed.
