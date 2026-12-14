From Stdlib Require Import Arith.PeanoNat List Bool Lia.
From PTSrk.ExplicitPTS Require Import ClosedTarget Intervals BlockNames CompactViews ParallelJudgments RecordRequests
  PRAMScan PRAMNames PRAMProgram PRAMTables PRAMRows PRAMClassifier PRAMViews PRAMClassifyProgram
  PRAMState PRAMPaths PRAMLiteral.

Definition root_token t:=match t with rank r=>rank_token r|symbol j=>global_token j
  |index k=>index_token k|ClosedTarget.node o _ _=>binary_token o end.
Lemma first_token t:nth 0 (Intervals.prefix t) (rank_token 0)=root_token t.
Proof. destruct t;reflexivity. Qed.
Lemma root_read text k t : placed text k t -> tokens_at text k=token_word (root_token t).
Proof. intros [P Q];unfold tokens_at;replace k with (k+0) by lia;
  rewrite <- (nested_read text (rank_token 0) k (size t) 0) by (pose proof (MarkedCursor.tree_positive t);lia);
  now rewrite Q,first_token. Qed.
Definition root_expr starts x:=match x with known_rank r=>Const (4*r)|x=>ReadAt LeftBank (Const (starts x)) end.
Definition encoded r:=match r with Some k=>S k|None=>0 end.
Definition head_code e:=Assign KeyReg e
  (Publish Lane (Select (eqE (Calc Times (Const 4) (Half (Half (Var KeyReg)))) (Var KeyReg))
                       (plusE (Const 1) (Half (Half (Var KeyReg)))) (Const 0))).
Definition root_code starts v:=match v with
  | missing|literal (virtual_product _ _)=>Publish Lane (Const 0)
  | component_rank p=>Publish Lane (ReadAt RightBank (Const p))
  | literal (single x)|weakened _ x=>head_code (root_expr starts x)
  | applied b a=>Branch (eqE (root_expr starts b) (Const 2)) (head_code (root_expr starts a)) (head_code (root_expr starts b)) end.
Lemma operand_read text starts counts a ranks :base_layout text starts counts a->forall x i rho,
  eval (banks (tokens_at text) ranks) i rho (root_expr starts x)=token_word (root_token (fetch a x)).
Proof. intros L x i rho;specialize (L x);destruct x;try reflexivity;apply root_read,L. Qed.
Lemma payload_recover k s:s<4->(4*k+s)/2/2=k.
Proof. intro S;rewrite Nat.Div0.div_div;change ((4*k+s)/4=k);replace (4*k+s) with (s+k*4) by lia;
  rewrite Nat.div_add,Nat.div_small by lia;lia. Qed.
Lemma root_rank m i rho e t : eval m i rho e=token_word (root_token t) ->
  execute m i rho (head_code e)=(i,encoded (is_rank t)).
Proof.
  intro Q;cbn [head_code execute eval setreg eqE plusE calculate];rewrite Q.
  destruct t as [r|j|k|o a b];try destruct o;cbn [root_token token_word is_rank encoded].
  - replace (4*r/2/2) with r by (replace (4*r) with (4*r+0) by lia;rewrite payload_recover by lia;reflexivity);
     now rewrite Nat.eqb_refl.
  - rewrite payload_recover by lia;match goal with |-context[Nat.b2n (?a=? ?b)]=>rewrite (proj2 (Nat.eqb_neq a b) ltac:(lia)) end;reflexivity.
  - rewrite payload_recover by lia;match goal with |-context[Nat.b2n (?a=? ?b)]=>rewrite (proj2 (Nat.eqb_neq a b) ltac:(lia)) end;reflexivity.
  - reflexivity.
  - reflexivity.
  - reflexivity.
Qed.
Definition head_stage text starts ranks v :=
  let m:=banks (tokens_at text) (fun p=>encoded (ranks p)) in let code:=root_code starts v in
  Stage 1 m code (fun _=>snd (execute m 0 initialized code)).
Theorem returns_head text starts counts a ranks v : base_layout text starts counts a ->
  let s:=head_stage text starts ranks v in
  legal_stage s /\stage_work s<=55 /\stage_span s<=55 /\
  completed s 0=encoded (demand_rank (contents a ranks v)).
Proof.
  intros Layout s;set (m:=banks (tokens_at text) (fun p=>encoded (ranks p))).
  assert (E:forall i,execute m i initialized (root_code starts v)=(i,encoded (demand_rank (contents a ranks v)))).
  { intro i;unfold root_code;destruct v as [|[x|x y]|k x|b x|p];cbn [contents value demand_rank head_rank];try reflexivity.
    - apply root_rank,operand_read with (counts:=counts);assumption.
    - apply root_rank,operand_read with (counts:=counts);assumption.
    - cbn [execute eqE eval calculate];assert (Read:eval m i initialized (root_expr starts b)=token_word (root_token (fetch a b))) by (apply operand_read with (counts:=counts);assumption);rewrite Read.
      assert (B:execute m i initialized (head_code (root_expr starts b))=(i,encoded (is_rank (fetch a b)))) by
        (apply root_rank,operand_read with (counts:=counts);assumption).
      assert (A:execute m i initialized (head_code (root_expr starts x))=(i,encoded (is_rank (fetch a x)))) by
        (apply root_rank,operand_read with (counts:=counts);assumption).
      destruct (fetch a b) as [r|j|[|k]|o u z];try destruct o;cbn [root_token token_word];
         try solve [match goal with |-context[Nat.b2n (?a=? ?c)]=>rewrite (proj2 (Nat.eqb_neq a c) ltac:(lia)) end;exact B];try exact B;exact A.
    - cbn [m execute eval banks rank_view];destruct (ranks p);reflexivity. }
  assert (D:forall i,write_at s i=(i,encoded (demand_rank (contents a ranks v)))) by exact E.
  assert (W:forall i,output s i=encoded (demand_rank (contents a ranks v))) by (intro;change (snd (execute m 0 initialized (root_code starts v))=encoded (demand_rank (contents a ranks v)));now rewrite E).
  assert (L:legal_stage s) by (split;intros;rewrite ?D,?W in *;cbn [fst snd] in *;auto).
  assert (C:budget (local s)<=55) by (unfold s,head_stage;cbn [local];destruct v as [|[x|x y]|k x|b x|p];
    try destruct b;try destruct x;cbn [root_code head_code root_expr budget expression_bound plusE eqE Nat.max Nat.add];lia).
  destruct (static_bound s 1 55 ltac:(reflexivity) C);split;[exact L|];split;[lia|];split;[lia|].
  rewrite barrier_exact by (auto||exact Nat.lt_0_1);unfold s,head_stage;cbn [output];fold m;now rewrite E.
Qed.
