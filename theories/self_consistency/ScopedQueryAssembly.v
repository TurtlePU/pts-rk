(** Actual compact path construction and serialization. Each allocated list or
    code node is charged; ignored beta payloads are never traversed. *)
From Stdlib Require Import Lists.List Arith.PeanoNat Lia.
From PTSrk Require Import Syntax Context.
From PTSrk.SelfConsistency Require Import StructuralCodes NativeProofCodes
  PositiveNormalizationCertificates PositiveNormalizationSerialization ReadbackScriptBounds
  PositiveNormalizationReductionProfile ScopedTermZipper ScopedQueryMoves
  ScopedQueryExecution ScopedQueryEncoding WorkerReachability.
Module ScopedQueryAssembly.
Import NativeProofCodes.NativeProofCodes PositiveNormalizationCertificates.PositiveNormalizationCertificates
  PositiveNormalizationSerialization.PositiveNormalizationSerialization ReadbackScriptBounds.ReadbackScriptBounds
  PositiveNormalizationReductionProfile.PositiveNormalizationReductionProfile
  ScopedTermZipper.ScopedTermZipper ScopedQueryMoves.ScopedQueryMoves
  ScopedQueryExecution.ScopedQueryExecution ScopedQueryEncoding.ScopedQueryEncoding
  WorkerReachability.WorkerReachability.

Definition decode_action c:=match c with
  |Atom ERefl=>Some (Down false)|Atom EReduce=>Some (Down true)
  |Pair (Atom ETrans) w=>option_map Expand (decodeW w)|_=>None end.
Fixpoint decode_actions c:=match c with
  |Atom NZero=>Some Datatypes.nil
  |Pair a xs=>match decode_action a,decode_actions xs with
    |Some a,Some xs=>Some (Datatypes.cons a xs)|_,_=>None end
  |_=>None end.
Lemma action_roundtrip a : decode_action (encode_action a)=Some a.
Proof. destruct a as [[|]|w];cbn [encode_action decode_action];try reflexivity;now rewrite wcert_roundtrip. Qed.
Theorem path_roundtrip xs : decode_actions (encode_actions xs)=Some xs.
Proof. induction xs;cbn [encode_actions decode_actions];rewrite ?action_roundtrip,?IHxs;reflexivity. Qed.

Fixpoint quote_step w : (WCert*code)*nat:=match w with
  |WBeta _ _=>((WBeta (NAtomic ASort) (NAtomic ASort),
      Pair (Atom SContract) (Pair (Pair (Atom CVar) (Atom TSort)) (Pair (Atom CVar) (Atom TSort)))),10)
  |WFunction w=>let r:=quote_step w in
      ((WFunction (fst (fst r)),Pair (Atom SAppLeft) (snd (fst r))),3+snd r) end.
Theorem quote_step_value w : fst (quote_step w)=(trim_step w,encodeW (trim_step w)).
Proof. induction w;cbn [quote_step trim_step encodeW encodeN encodeA fst snd];[reflexivity|now rewrite IHw]. Qed.
Theorem quote_step_work w : snd (quote_step w)<=2*code_size (encodeW (trim_step w)).
Proof. induction w;cbn [quote_step trim_step encodeW encodeN encodeA code_size snd];lia. Qed.
Definition quote_action a : (action*code)*nat:=match a with
  |Down side=>((Down side,encode_action (Down side)),1)
  |Expand w=>let r:=quote_step w in ((Expand (fst (fst r)),Pair (Atom ETrans) (snd (fst r))),3+snd r) end.
Lemma quote_action_value a : fst (quote_action a)=(compact a,encode_action (compact a)).
Proof. destruct a;cbn [quote_action compact encode_action fst];[reflexivity|rewrite quote_step_value;reflexivity]. Qed.
Lemma quote_action_work a : snd (quote_action a)<=2*code_size (encode_action (compact a)).
Proof. destruct a as [[|]|w];cbn [quote_action compact encode_action code_size snd];try lia.
  pose proof (quote_step_work w);lia. Qed.
Fixpoint quote_path xs : (list action*code)*nat:=match xs with
  |Datatypes.nil=>((Datatypes.nil,Atom NZero),1)
  |Datatypes.cons a xs=>let r:=quote_action a in let s:=quote_path xs in
    ((Datatypes.cons (fst (fst r)) (fst (fst s)),Pair (snd (fst r)) (snd (fst s))),2+snd r+snd s) end.
Theorem quote_path_value xs : fst (quote_path xs)=(map compact xs,encode_actions (map compact xs)).
Proof. induction xs;cbn [quote_path map encode_actions fst];[reflexivity|rewrite quote_action_value,IHxs;reflexivity]. Qed.
Theorem quote_path_work xs : snd (quote_path xs)<=2*code_size (encode_actions (map compact xs)).
Proof. induction xs;cbn [quote_path map encode_actions snd];[cbn;lia|].
  pose proof (quote_action_work a);cbn [code_size];lia. Qed.

Fixpoint append_run (xs ys : list action) : list action*nat:=match xs with
  |Datatypes.nil=>(ys,1)
  |Datatypes.cons x xs=>let r:=append_run xs ys in (Datatypes.cons x (fst r),1+snd r) end.
Lemma append_value xs ys : fst (append_run xs ys)=List.app xs ys.
Proof. induction xs;cbn [append_run List.app fst];congruence. Qed.
Lemma append_work xs ys : snd (append_run xs ys)=length xs+1.
Proof. induction xs;cbn [append_run length snd];lia. Qed.

(** Incremental updates use the actual list append used in reached_append.
    This accounts for copying earlier path prefixes as well as quoting steps. *)
Fixpoint assemble xs acc : list action*nat:=match xs with
  |Datatypes.nil=>(acc,1)
  |Datatypes.cons a xs=>let q:=quote_action a in
    let p:=append_run acc (Datatypes.cons (fst (fst q)) Datatypes.nil) in
    let r:=assemble xs (fst p) in (fst r,2+snd q+snd p+snd r) end.
Theorem assemble_value xs : forall acc,fst (assemble xs acc)=List.app acc (map compact xs).
Proof. induction xs;intro acc;cbn [assemble map fst];[now rewrite app_nil_r|].
  rewrite IHxs,append_value,quote_action_value;cbn [fst];rewrite <-app_assoc;reflexivity. Qed.
Theorem assemble_work xs : forall acc,
  snd (assemble xs acc)<=snd (quote_path xs)+length xs*(length acc+length xs+3).
Proof.
  induction xs as [|a xs IH];intro acc;cbn [assemble quote_path length snd];[lia|].
  specialize (IH (fst (append_run acc (Datatypes.cons (fst (fst (quote_action a))) Datatypes.nil)))).
  rewrite append_value,List.length_app in IH;cbn [length] in IH;rewrite append_work,append_value;nia.
Qed.
Definition path_charge H M:=2*(1+(H+M)*(3*M+3))+(H+M)*(H+M+3).
Theorem executed_assembly xs k (x y : configuration k) ps H M :
  Profile (root x) H M -> fst (execute xs x)=Some (y,ps) ->
  let r:=assemble xs Datatypes.nil in
  fst (execute (fst r) x)=Some (y,ps) /\
  code_size (encode_actions (fst r))<=1+(H+M)*(3*M+3) /\ snd r<=path_charge H M.
Proof.
  intros HP EX r;unfold r;rewrite assemble_value;cbn [List.app].
  pose proof (execution_code xs k x y ps H M HP EX) as HC.
  pose proof (executed_action_bound xs k x y ps H M HP EX) as HL.
  pose proof (quote_path_work xs) as HQ.
  pose proof (assemble_work xs Datatypes.nil) as HW;cbn [length] in HW.
  rewrite compact_execution;split;[exact EX|split;[nia|unfold path_charge;nia]].
Qed.
End ScopedQueryAssembly.
Print Assumptions ScopedQueryAssembly.path_roundtrip.
Print Assumptions ScopedQueryAssembly.quote_path_value.
Print Assumptions ScopedQueryAssembly.quote_path_work.
Print Assumptions ScopedQueryAssembly.assemble_value.
Print Assumptions ScopedQueryAssembly.executed_assembly.
