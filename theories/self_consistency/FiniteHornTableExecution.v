(** Costed serialization, parsing and verification of literal Horn tables. *)
From Stdlib Require Import Lists.List Bool.Bool Arith.PeanoNat Lia.
From PTSrk.SelfConsistency Require Import StructuralCodes ExplicitDecoderExecution
  StructuralSerializationExecution FiniteHornClosure FiniteHornExecution FiniteHornTables.
Module FiniteHornTableExecution.
Import ListNotations FiniteHornClosure.FiniteHornClosure FiniteHornExecution.FiniteHornExecution
  FiniteHornTables.FiniteHornTables ExplicitDecoderExecution.ExplicitDecoderExecution.
Fixpoint numbers_encode xs : code*nat:=match xs with
  | []=>(Atom NZero,1)|x::xs=>let a:=StructuralSerializationExecution.nat_run x in
      let b:=numbers_encode xs in (Pair (fst a) (fst b),1+snd a+snd b) end.
Definition rule_encode r:=let a:=StructuralSerializationExecution.nat_run (conclusion r) in
  let b:=numbers_encode (premises r) in (Pair (fst a) (fst b),1+snd a+snd b).
Fixpoint table_encode xs : code*nat:=match xs with
  | []=>(Atom NZero,1)|x::xs=>let a:=rule_encode x in let b:=table_encode xs in
      (Pair (fst a) (fst b),1+snd a+snd b) end.
Lemma numbers_encode_value xs : fst (numbers_encode xs)=encode_numbers xs.
Proof. induction xs;cbn [numbers_encode encode_numbers fst];[reflexivity|].
  rewrite StructuralSerializationExecution.nat_value,IHxs;reflexivity. Qed.
Lemma rule_encode_value r : fst (rule_encode r)=encode_rule r.
Proof. unfold rule_encode,encode_rule;cbn [fst];rewrite StructuralSerializationExecution.nat_value,numbers_encode_value;reflexivity. Qed.
Theorem table_encode_value xs : fst (table_encode xs)=encode_table xs.
Proof. induction xs;cbn [table_encode encode_table fst];[reflexivity|].
  rewrite rule_encode_value,IHxs;reflexivity. Qed.
Lemma numbers_encode_work xs H : Forall (fun x=>x<=H) xs->
  snd (numbers_encode xs)<=1+9*(H+1)*length xs.
Proof. intro HS;induction HS;cbn [numbers_encode snd length];[lia|].
  pose proof (StructuralSerializationExecution.nat_work x);nia. Qed.
Lemma rule_encode_work r H : rule_bounded H r->
  snd (rule_encode r)<=12*(H+1)*(1+length (premises r)).
Proof. intros [HC HP];unfold rule_encode;cbn [snd];
  pose proof (numbers_encode_work _ _ HP);
  pose proof (StructuralSerializationExecution.nat_work (conclusion r));nia. Qed.
Theorem table_encode_work rows H : Forall (rule_bounded H) rows->
  snd (table_encode rows)<=1+16*(H+1)*weight rows.
Proof. intro HS;induction HS;cbn [table_encode snd weight];[lia|].
  pose proof (rule_encode_work _ _ H0);nia. Qed.

Fixpoint numbers_decode c : option (list nat)*nat:=match c with
  | Atom NZero=>ret []
  | Pair x xs=>x <~ nat_run x ;; xs <~ numbers_decode xs ;; ret (x::xs)
  | _=>fail end.
Definition rule_decode c:=match c with
  | Pair x xs=>x <~ nat_run x ;; xs <~ numbers_decode xs ;; ret (Rule x xs)
  | _=>fail end.
Fixpoint table_decode c : option (list rule)*nat:=match c with
  | Atom NZero=>ret []
  | Pair x xs=>x <~ rule_decode x ;; xs <~ table_decode xs ;; ret (x::xs)
  | _=>fail end.
Lemma numbers_decode_value c : fst (numbers_decode c)=decode_numbers c.
Proof. induction c as [t|a IHa b IHb];[destruct t;reflexivity|].
  cbn [numbers_decode decode_numbers];apply bind_agrees;[apply nat_value|intro];
    apply bind_agrees;[exact IHb|intro;reflexivity]. Qed.
Lemma rule_decode_value c : fst (rule_decode c)=decode_rule c.
Proof. destruct c;[reflexivity|];cbn [rule_decode decode_rule];apply bind_agrees;[apply nat_value|intro];
  apply bind_agrees;[apply numbers_decode_value|intro;reflexivity]. Qed.
Theorem table_decode_value c : fst (table_decode c)=decode_table c.
Proof. induction c as [t|a IHa b IHb];[destruct t;reflexivity|].
  cbn [table_decode decode_table];apply bind_agrees;[apply rule_decode_value|intro];
    apply bind_agrees;[exact IHb|intro;reflexivity]. Qed.
Lemma numbers_decode_work c : snd (numbers_decode c)<=16*code_size c.
Proof. induction c as [t|a IHa b IHb];[destruct t;cbn [numbers_decode ret fail snd code_size];lia|].
  cbn [numbers_decode];eapply Nat.le_trans;[apply bind_work;[apply nat_work|intros;
    apply bind_work;[exact IHb|intros;cbn [ret snd];reflexivity]]|cbn [code_size];lia]. Qed.
Lemma rule_decode_work c : snd (rule_decode c)<=32*code_size c.
Proof. destruct c;[cbn [rule_decode fail snd code_size];lia|].
  cbn [rule_decode];eapply Nat.le_trans;[apply bind_work;[apply nat_work|intros;
    apply bind_work;[apply numbers_decode_work|intros;cbn [ret snd];reflexivity]]|cbn [code_size];lia]. Qed.
Theorem table_decode_work c : snd (table_decode c)<=64*code_size c.
Proof. induction c as [t|a IHa b IHb];[destruct t;cbn [table_decode ret fail snd code_size];lia|].
  cbn [table_decode];eapply Nat.le_trans;[apply bind_work;[apply rule_decode_work|intros;
    apply bind_work;[exact IHb|intros;cbn [ret snd];reflexivity]]|cbn [code_size];lia]. Qed.

Fixpoint numbers_equal_run xs ys : bool*nat:=match xs,ys with
  | [],[]=>(true,1)|x::xs,y::ys=>let r:=numbers_equal_run xs ys in
      (Nat.eqb x y&&fst r,2+snd r)|_,_=>(false,1) end.
Definition rule_equal_run r s:=let q:=numbers_equal_run (premises r) (premises s) in
  (Nat.eqb (conclusion r) (conclusion s)&&fst q,2+snd q).
Fixpoint rule_member_run r rs : bool*nat:=match rs with
  | []=>(false,1)|s::rs=>let q:=rule_equal_run r s in
      if fst q then (true,1+snd q) else let b:=rule_member_run r rs in
        (fst b,1+snd q+snd b) end.
Lemma numbers_equal_value xs : forall ys,fst (numbers_equal_run xs ys)=numbers_eqb xs ys.
Proof. induction xs;intros [|y ys];cbn [numbers_equal_run numbers_eqb fst];try reflexivity;rewrite IHxs;reflexivity. Qed.
Lemma rule_equal_value r s : fst (rule_equal_run r s)=rule_eqb r s.
Proof. unfold rule_equal_run,rule_eqb;cbn [fst];rewrite numbers_equal_value;reflexivity. Qed.
Lemma rule_member_value r rs : fst (rule_member_run r rs)=existsb (rule_eqb r) rs.
Proof. induction rs;cbn [rule_member_run existsb fst];[reflexivity|];rewrite rule_equal_value;
  destruct (rule_eqb r a);cbn [fst];auto. Qed.
Lemma numbers_equal_work xs : forall ys,snd (numbers_equal_run xs ys)<=2*length xs+1.
Proof. induction xs;intros [|y ys];cbn [numbers_equal_run snd length];try lia;pose proof (IHxs ys);lia. Qed.
Lemma rule_equal_work r s : snd (rule_equal_run r s)<=2*length (premises r)+3.
Proof. unfold rule_equal_run;cbn [snd];pose proof (numbers_equal_work (premises r) (premises s));lia. Qed.
Lemma rule_member_work r rs : snd (rule_member_run r rs)<=1+length rs*(2*length (premises r)+4).
Proof. induction rs;cbn [rule_member_run snd length];[lia|];pose proof (rule_equal_work r a);
  destruct (fst (rule_equal_run r a));cbn [snd];nia. Qed.
Fixpoint check_run rs rows : bool*nat:=match rows with
  | []=>(true,1)|r::rows=>let t:=check_run rs rows in let m:=rule_member_run r rs in
      let h:=heads_run rows in let e:=enabled_run (premises r) (fst h) in
      ((fst t&&fst m)&&fst e,4+snd t+snd m+snd h+snd e) end.
Theorem check_value rs rows : fst (check_run rs rows)=check rs rows.
Proof. induction rows;cbn [check_run check heads_run fst];[reflexivity|].
  rewrite IHrows,rule_member_value,enabled_value;reflexivity. Qed.
Theorem check_work rs rows : snd (check_run rs rows)<=1+16*weight rows*(length rs+length rows+1).
Proof.
  induction rows as [|r rows IH];cbn [check_run heads_run snd fst weight length];[lia|].
  pose proof (rule_member_work r rs) as HM.
  pose proof (enabled_work (premises r) (heads rows)) as HE.
  assert (HL:length (heads rows)=length rows) by apply length_map.
  rewrite HL in HE;nia.
Qed.
Definition accepts_run rs c x : bool*nat:=let d:=table_decode c in
  match fst d with
  | None=>(false,2+snd d)
  | Some rows=>let q:=check_run rs rows in let h:=heads_run rows in
      let m:=member_run x (fst h) in (fst q&&fst m,4+snd d+snd q+snd h+snd m) end.
Theorem accepts_value rs c x : fst (accepts_run rs c x)=accepts rs c x.
Proof. unfold accepts_run,accepts;rewrite table_decode_value;destruct (decode_table c);[|reflexivity].
  cbn [heads_run fst];rewrite check_value,member_value;reflexivity. Qed.
Theorem emitted_check_work rs rows x :
  snd (accepts_run rs (encode_table rows) x)<=
    8+64*code_size (encode_table rows)+16*weight rows*(length rs+length rows+1)+3*length rows.
Proof.
  unfold accepts_run;rewrite table_decode_value,table_roundtrip;cbn [heads_run fst snd].
  pose proof (table_decode_work (encode_table rows));pose proof (check_work rs rows);
    pose proof (member_work x (heads rows));unfold heads in *;rewrite length_map in *;lia.
Qed.
End FiniteHornTableExecution.
Print Assumptions FiniteHornTableExecution.table_encode_value.
Print Assumptions FiniteHornTableExecution.table_encode_work.
Print Assumptions FiniteHornTableExecution.table_decode_value.
Print Assumptions FiniteHornTableExecution.table_decode_work.
Print Assumptions FiniteHornTableExecution.check_value.
Print Assumptions FiniteHornTableExecution.check_work.
Print Assumptions FiniteHornTableExecution.accepts_value.
Print Assumptions FiniteHornTableExecution.emitted_check_work.
