(** Fixed two-occurrence and zero-occurrence resource beta cases. The
    checker is the independent whole resource grammar, not the old identity
    observer. Context order/multiplicity and literal annotations are retained. *)
From Stdlib Require Import Lists.List Bool.Bool Arith.PeanoNat Lia.
From PTSrk Require Import -(notations) Syntax.
From PTSrk Require Import Reduction AbstractRewriting.
From PTSrk.SelfConsistency Require Import StructuralCodes ResourceTyping ResourceOccurrenceSource ResourceOccurrenceRaw.
Import ListNotations.

Module ResourceTypingBeta.
Import ResourceTyping.ResourceTyping.
Definition one A := rcons A rnil.
Definition two A B := rcons A (one B).
Definition function_type A B R := arrow(one A)(arrow(one B)R).
Definition dup_body {n}(j:Fin n) : Term nat(S n) :=
  app(app(var(fsucc j))(var fzero))(var fzero).
Definition dup_redex {n}(j:Fin n)(ann u:Term nat n) := app(lam ann(dup_body j))u.
Definition dup_contractum {n}(j:Fin n)(u:Term nat n) := app(app(var j)u)u.
Definition dup_input A B R d1 d2 :=
  rapp(rabs(rapp(rapp(rvar(function_type A B R))(one(rvar A)))(one(rvar B))))(two d1 d2).
Definition dup_output A B R d1 d2 :=
  rapp(rapp(rvar(function_type A B R))(one d1))(one d2).

(** This output-neutral expression exposes BOTH exact type comparisons.
    It contains no validity assertion about the intended output certificate. *)
Definition duplicate_result j A B R (p q:option judgment) : option judgment :=
  if typeb A && typeb B && typeb R then
    match p,q with
    | Some(G,T),Some(D,U) =>
      if code_eqb T A && code_eqb U B
      then Some(((j,function_type A B R)::G)++D,R) else None
    | _,_=>None end
  else None.

Theorem duplicate_input_expression selected n (j:Fin n)(ann u:Term nat n) A B R d1 d2 :
  infer selected (dup_redex j ann u)(dup_input A B R d1 d2)=
  duplicate_result(fin_number j)A B R(infer selected u d1)(infer selected u d2).
Proof.
  unfold dup_redex,dup_body,dup_input,duplicate_result.
  cbn[infer rapp rabs rvar function_type arrow one two rcons rnil typeb typesb check_args bound outer fin_number andb List.app].
  destruct(typeb A) eqn:HA; destruct(typeb B) eqn:HB; destruct(typeb R) eqn:HR;
    repeat first [rewrite HA|rewrite HB|rewrite HR|rewrite code_eqb_refl|
      progress cbn[infer rapp rabs rvar function_type arrow one two rcons rnil typeb typesb check_args bound outer fin_number andb List.app]];
    try reflexivity.
  destruct(infer selected u d1) as[[G T]|]; [|reflexivity].
  destruct(infer selected u d2) as[[D U]|]; [|reflexivity].
  destruct(code_eqb T A), (code_eqb U B); cbn; try reflexivity.
  now rewrite !app_nil_r.
Qed.

Theorem duplicate_output_expression selected n (j:Fin n)(u:Term nat n) A B R d1 d2 :
  infer selected (dup_contractum j u)(dup_output A B R d1 d2)=
  duplicate_result(fin_number j)A B R(infer selected u d1)(infer selected u d2).
Proof.
  unfold dup_contractum,dup_output,duplicate_result.
  cbn[infer rapp rvar function_type arrow one two rcons rnil typeb typesb check_args fin_number andb List.app].
  destruct(typeb A) eqn:HA; destruct(typeb B) eqn:HB; destruct(typeb R) eqn:HR;
    repeat first [rewrite HA|rewrite HB|rewrite HR|rewrite code_eqb_refl|
      progress cbn[infer rapp rabs rvar function_type arrow one two rcons rnil typeb typesb check_args bound outer fin_number andb List.app]];
    try reflexivity.
  destruct(infer selected u d1) as[[G T]|] eqn:E1; [|reflexivity].
  destruct(infer selected u d2) as[[D U]|] eqn:E2; cbn; try reflexivity.
  - destruct(code_eqb T A) eqn:ET; destruct(code_eqb U B) eqn:EU;
      repeat first[rewrite E1|rewrite E2|rewrite ET|rewrite EU|progress cbn];
      try reflexivity; now rewrite !app_nil_r.
  - destruct(code_eqb T A); cbn; now rewrite ?E2.
Qed.

Theorem duplicate_checker_exact selected n (j:Fin n)(ann u:Term nat n) A B R d1 d2 :
  infer selected (dup_redex j ann u)(dup_input A B R d1 d2)=
  infer selected (dup_contractum j u)(dup_output A B R d1 d2).
Proof. rewrite duplicate_input_expression,duplicate_output_expression; reflexivity. Qed.

Definition erase_redex {n}(j:Fin n)(ann u:Term nat n) := app(lam ann(var(fsucc j)))u.
Definition erase_input R := rapp(rabs(rvar R))rnil.
Theorem erase_checker_exact selected n (j:Fin n)(ann u:Term nat n) R :
  infer selected (erase_redex j ann u)(erase_input R)=infer selected (var j)(rvar R).
Proof.
  unfold erase_redex,erase_input;cbn[infer rapp rabs rvar check_args rnil fin_number].
  destruct(typeb R);reflexivity.
Qed.

Definition has_type A (p:option judgment) : bool :=
  match p with Some(_,T)=>code_eqb T A|None=>false end.
Definition accepted_result (p:option judgment) : bool :=
  match p with Some _=>true|None=>false end.
Lemma duplicate_boolean j A B R p q :
  accepted_result(duplicate_result j A B R p q)=
  (typeb A && typeb B && typeb R) && (has_type A p && has_type B q).
Proof.
  unfold accepted_result,duplicate_result,has_type.
  destruct(typeb A && typeb B && typeb R); [|reflexivity].
  destruct p as[[G T]|],q as[[D U]|]; cbn; try reflexivity.
  - destruct(code_eqb T A), (code_eqb U B); reflexivity.
  - now destruct(code_eqb T A).
Qed.
Theorem duplicate_acceptance_expression selected n(j:Fin n)(ann u:Term nat n)A B R d1 d2 :
  valid selected n (encode_term(dup_redex j ann u))(dup_input A B R d1 d2)=
  (typeb A && typeb B && typeb R) &&
    (has_type A(infer selected u d1) && has_type B(infer selected u d2)).
Proof.
  unfold valid; rewrite infer_raw_quote,duplicate_input_expression.
  apply duplicate_boolean.
Qed.
Theorem duplicate_acceptance_exact selected n(j:Fin n)(ann u:Term nat n)A B R d1 d2 :
  valid selected n (encode_term(dup_redex j ann u))(dup_input A B R d1 d2)=
  valid selected n (encode_term(dup_contractum j u))(dup_output A B R d1 d2).
Proof. unfold valid; rewrite !infer_raw_quote,duplicate_checker_exact; reflexivity. Qed.
Theorem duplicate_original_beta n(j:Fin n)(ann u:Term nat n) :
  dup_redex j ann u →ᵝ dup_contractum j u.
Proof. exact(ResourceOccurrenceSource.duplicate_beta ann (var j) u). Qed.
Theorem erase_original_beta n(j:Fin n)(ann u:Term nat n) :
  erase_redex j ann u →ᵝ var j.
Proof. unfold erase_redex; change(app(lam ann(var(fsucc j)))u →ᵝ subst(var(fsucc j))u);constructor. Qed.
Theorem erase_acceptance_exact selected n(j:Fin n)(ann u:Term nat n)R :
  valid selected n (encode_term(erase_redex j ann u))(erase_input R)=
  valid selected n (encode_term(var j))(rvar R).
Proof. unfold valid;rewrite !infer_raw_quote,erase_checker_exact;reflexivity. Qed.

(** An inverse parser checks the fixed wrappers and the function-type field;
    the two returned argument proof codes are kept untouched. *)
Definition expand_duplicate A B R c :=
  match ResourceOccurrenceRaw.split_output c with
  | Some(k,d1,d2) => if code_eqb k (rvar(function_type A B R))
      then Some(dup_input A B R d1 d2) else None
  | None=>None end.
Theorem expand_duplicate_exact A B R c expanded :
  expand_duplicate A B R c=Some expanded ->
  exists d1 d2,c=dup_output A B R d1 d2 /\ expanded=dup_input A B R d1 d2.
Proof.
  unfold expand_duplicate;destruct(ResourceOccurrenceRaw.split_output c)as[[[k d1]d2]|]eqn:H;[|discriminate].
  destruct(code_eqb k (rvar(function_type A B R)))eqn:He;[|discriminate].
  apply code_eqb_exact in He;subst k;intro E;inversion E;subst expanded.
  apply ResourceOccurrenceRaw.split_output_exact in H.
  exists d1,d2;split;[exact H|reflexivity].
Qed.
Theorem inverse_checker_exact selected n(j:Fin n)(ann u:Term nat n)A B R c expanded :
  expand_duplicate A B R c=Some expanded ->
  infer selected (dup_redex j ann u)expanded=infer selected (dup_contractum j u)c.
Proof.
  intro H;destruct(expand_duplicate_exact _ _ _ _ _ H)as[d1[d2[-> ->]]].
  apply duplicate_checker_exact.
Qed.
Theorem inverse_parser_complete A B R d1 d2 :
  expand_duplicate A B R(dup_output A B R d1 d2)=Some(dup_input A B R d1 d2).
Proof. unfold expand_duplicate;cbn[ResourceOccurrenceRaw.split_output ResourceOccurrenceRaw.app_view ResourceOccurrenceRaw.singleton_view dup_output rapp one rcons rnil]; now rewrite code_eqb_refl. Qed.

(** Two genuinely different witnesses/type assignments for the SAME variable.
    The context keeps both entries; no idempotence/permutation law is used. *)
Theorem distinct_two_occurrences selected :
  rvar ground <> rvar(arrow rnil ground) /\
  infer selected (dup_contractum (@fsucc 1 fzero) (var fzero))
    (dup_output ground (arrow rnil ground) ground (rvar ground)(rvar(arrow rnil ground)))=
    Some([(1,function_type ground(arrow rnil ground)ground);(0,ground);(0,arrow rnil ground)],ground).
Proof. split;[discriminate|reflexivity]. Qed.
Definition delta {n}:Term nat n := lam(𝓤 0)(app(var fzero)(var fzero)).
Definition omega {n}:Term nat n := app delta delta.
Theorem omega_self_beta n : @omega n →ᵝ omega.
Proof.
  change (step nat n (app (@delta n) delta)
    (subst (app (@var nat (S n) fzero)(var fzero)) delta)).
  apply step_beta.
Qed.
Theorem erased_omega_accepted selected :
  infer selected (erase_redex (@fzero 0)(𝓤 0)omega)(erase_input ground)=Some([(0,ground)],ground).
Proof. rewrite erase_checker_exact;reflexivity. Qed.

Print Assumptions duplicate_checker_exact.
Print Assumptions duplicate_acceptance_expression.
Print Assumptions inverse_checker_exact.
Print Assumptions duplicate_original_beta.
Print Assumptions erase_checker_exact.
Print Assumptions erase_original_beta.
Print Assumptions distinct_two_occurrences.
Print Assumptions erased_omega_accepted.

End ResourceTypingBeta.
