From Stdlib Require Import Arith.PeanoNat Lists.List Bool.Bool Lia.
From PTSrk.ExplicitPTS Require Import NetAdd NetVector.
From PTSrk.ExplicitPTS.research Require Import RadixChoiceIndex RadixChoiceBuild.
From PTSrk.ExplicitPTS.research Require RadixRAMTrie.
Import ListNotations.
Set Implicit Arguments.

Definition get f i k (db:databases) := match k with
 | None => RadixRAMTrie.read (basekey f i) (fst db)
 | Some x => RadixRAMTrie.read (groupkey f i x) (snd db) end.
Definition key_width f (k:option(list bool)) := match k with None=>True |Some x=>length x=f end.
Definition same_key (a b:option(list bool)) : {a=b}+{a<>b}.
Proof. decide equality;apply list_eq_dec,Bool.bool_dec. Defined.

Lemma owner_inj f i j : i<2^f -> j<2^f -> digits f i=digits f j -> i=j.
Proof. intros I J D;apply(f_equal number)in D;now rewrite !digits_number in D by assumption. Qed.

Lemma group_inj f i j x y : length x=f -> length y=f ->
 i<2^f -> j<2^f -> groupkey f i x=groupkey f j y -> x=y /\ i=j.
Proof. intros L R I J E;unfold groupkey in E.
 assert(X:x=y).
 { apply(f_equal(firstn f))in E;rewrite !firstn_app,L,R,Nat.sub_diag,!firstn_O,!app_nil_r in E.
   assert(A:firstn f x=x)by(apply firstn_all2;lia);assert(B:firstn f y=y)by(apply firstn_all2;lia);now rewrite A,B in E. }
 subst y;split;auto;apply(@owner_inj f i j I J);now apply app_inv_head in E. Qed.

Lemma wrote f i j k n u probe db :
 valid f db -> key_width f k -> key_width f probe -> i<2^f -> u<2^f ->
 get f u probe(update f i j db(k,n))=
 if Nat.eq_dec i u then if same_key k probe then Some(cell f j n) else get f u probe db
 else get f u probe db.
Proof.
 destruct db as[l r],k as[x|],probe as[y|];intros[[L LB][R RB]] X Y I U;
 cbn[get update fst snd];cbn[fst snd]in L,R;cbn[key_width]in X,Y.
 - rewrite (@RadixRAMTrie.read_write(groupkey f i x)(cell f j n)r ltac:(now rewrite group_length)
    (groupkey f u y)ltac:(now rewrite !group_length)).
   destruct(list_eq_dec Bool.bool_dec(groupkey f i x)(groupkey f u y))as[E|N].
   + destruct(@group_inj f i u x y X Y I U E)as[-> ->];destruct(Nat.eq_dec u u),(same_key(Some y)(Some y));congruence.
   + destruct(Nat.eq_dec i u)as[->|];[destruct(same_key(Some x)(Some y));[congruence|reflexivity]|reflexivity].
 - destruct(Nat.eq_dec i u),(same_key(Some x)None);congruence.
 - destruct(Nat.eq_dec i u),(same_key None(Some y));congruence.
 - unfold basekey;rewrite (@RadixRAMTrie.read_write(digits f i)(cell f j n)l ltac:(now rewrite digits_length)
    (digits f u)ltac:(now rewrite !digits_length)).
   destruct(list_eq_dec Bool.bool_dec(digits f i)(digits f u))as[E|N],(Nat.eq_dec i u),(same_key None None);
   try congruence;exfalso;match goal with H:i<>u |- _=>apply H end;now apply(@owner_inj f i u).
Qed.

Lemma rows_valid f i rs : Forall(width f)rs -> forall j db,
 valid f db -> valid f(add_rows f i j db rs).
Proof. induction 1;intros;cbn[add_rows];auto;apply IHForall;now apply update_ok. Qed.

Lemma rows_away f i rs : Forall(width f)rs -> forall j db u probe,
 valid f db -> key_width f probe -> i<2^f -> u<2^f ->
 (i<>u \/ ~In probe(map fst rs)) ->
 get f u probe(add_rows f i j db rs)=get f u probe db.
Proof. induction 1 as[|[k n]rs W Ws IH];intros j db u probe V Q I U Miss;[reflexivity|].
 cbn[map fst]in Miss;cbn[add_rows];assert(V1:=@update_ok f i j db(k,n)V W).
 assert(M1:i<>u \/ ~In probe(map fst rs))by(destruct Miss as[D|D];[now left|right;intro B;apply D;now right]).
 rewrite(IH(S j)(update f i j db(k,n))u probe V1 Q I U M1).
 rewrite wrote by assumption;destruct(Nat.eq_dec i u),(same_key k probe);try reflexivity;destruct Miss as[D|D];[congruence|exfalso;apply D;now left]. Qed.

Lemma rows_hit f i rs : Forall(width f)rs -> NoDup(map fst rs) -> forall j db t k n,
 valid f db -> i<2^f -> nth_error rs t=Some(k,n) ->
 get f i k(add_rows f i j db rs)=Some(cell f(j+t)n).
Proof. induction 1 as[|[x e]rs W Ws IH];intros Unique j db [|t] k n V I At;try discriminate;
 cbn[nth_error]in At;inversion Unique as[|? ? Fresh Rest];subst.
 - injection At as -> ->;cbn[add_rows];assert(V1:=@update_ok f i j db(k,n)V W).
   rewrite(@rows_away f i rs Ws(S j)(update f i j db(k,n))i k V1 W I I (or_intror Fresh)).
   rewrite wrote by assumption;rewrite Nat.add_0_r;destruct(Nat.eq_dec i i),(same_key k k);congruence.
 - cbn[add_rows];replace(j+S t)with(S j+t)by lia;apply IH;auto using update_ok. Qed.

Lemma index_future f bs : Forall(width_ok f)bs -> forall i j db u probe,
 valid f db -> key_width f probe -> i+length bs<2^f -> u<i ->
 get f u probe(index f i j db bs)=get f u probe db.
Proof. induction 1 as[|[[p e]rs]bs W Ws IH];intros i j db u probe V Q I U;[reflexivity|].
 cbn[length]in I;cbn[index].
 rewrite(IH(S i)(j+length rs)(add_rows f i j db rs)u probe(@rows_valid f i rs W j db V)Q ltac:(lia)ltac:(lia)).
 apply rows_away;try assumption;try lia;left;lia. Qed.

Lemma index_at f bs : Forall(width_ok f)bs -> Forall(fun b=>NoDup(map fst(snd b)))bs ->
 forall i j db u p e rs,
 valid f db -> i+length bs<2^f -> nth_error bs u=Some(p,e,rs) ->
 forall t k n, nth_error rs t=Some(k,n) ->
 get f(i+u)k(index f i j db bs)=Some(cell f(j+mass(firstn u bs)+t)n).
Proof. induction 1 as[|[[p0 e0]rows]bs W Ws IH];intros Keys i j db [|u] p e rs V I At t k n AtRow;
 try discriminate;inversion Keys as[|? ? Unique Rest];subst;cbn[nth_error]in At;cbn[length]in I.
 - injection At as -> -> ->;cbn[firstn mass fold_right];rewrite !Nat.add_0_r;cbn[index].
   assert(Q:key_width f k)by(apply Forall_forall with(x:=(k,n))in W;[exact W|eapply nth_error_In,AtRow]).
   rewrite(@index_future f bs Ws(S i)(j+length rs)(add_rows f i j db rs)i k(@rows_valid f i rs W j db V)Q ltac:(lia)ltac:(lia)).
   apply rows_hit;auto;lia.
 - cbn[index firstn];change(mass((p0,e0,rows)::firstn u bs))with(length rows+mass(firstn u bs)).
   replace(i+S u)with(S i+u)by lia;rewrite Nat.add_assoc.
   exact(IH Rest(S i)(j+length rows)(add_rows f i j db rows)u p e rs(@rows_valid f i rows W j db V)ltac:(lia)At t k n AtRow). Qed.
Print Assumptions index_at.

Lemma index_absent f bs : Forall(width_ok f)bs -> forall i j db u p e rs k,
 valid f db -> i+length bs<2^f -> key_width f k -> nth_error bs u=Some(p,e,rs) ->
 ~In k(map fst rs) -> get f(i+u)k(index f i j db bs)=get f(i+u)k db.
Proof. induction 1 as[|[[p0 e0]rows]bs W Ws IH];intros i j db [|u] p e rs k V I Q At Ab;try discriminate;cbn[nth_error]in At;cbn[length]in I.
 - injection At as -> -> ->;rewrite Nat.add_0_r;cbn[index].
   rewrite(@index_future f bs Ws(S i)(j+length rs)(add_rows f i j db rs)i k(@rows_valid f i rs W j db V)Q ltac:(lia)ltac:(lia)).
   exact(@rows_away f i rs W j db i k V Q ltac:(lia)ltac:(lia)(or_intror Ab)).
 - cbn[index];replace(i+S u)with(S i+u)by lia;rewrite(IH(S i)(j+length rows)(add_rows f i j db rows)u p e rs k(@rows_valid f i rows W j db V)ltac:(lia)Q At Ab).
   apply nth_error_Some in At || assert(U:u<length bs)by(apply nth_error_Some;congruence).
   apply rows_away;try assumption;try lia;left;lia. Qed.
Print Assumptions index_absent.
