(** Finite constructor headers surrounding native code holes.  These exact
    shapes expose only the boundaries justified by the literal graphs. *)
From Stdlib Require Import Lists.List NArith.NArith.
From Hw Require Import Syntax Theories BinaryCodec BitAccess
  EARelationalSemantics EARelationalModelLaws EANativeCodingSyntax EANativeEvalTactics
  EAAckermannNumerals EAProofSyntaxPatterns EAProofSyntaxHConstructors
  EAProofNativeSyntaxValues EAProofNativeSyntaxFork EAProofNativeSyntaxPrefix
  EAProofNativeSyntaxPatterns EAProofNativeAtomsValues.
Import ListNotations.
Unset Implicit Arguments.

Fixpoint eas_tagged_pattern (tags : list code_tree) body := match tags with
  | [] => body | t::ts => EAPFork (EAPFixed t) (eas_tagged_pattern ts body) end.
Fixpoint eas_tagged_values M rho (tags : list code_tree) (P : er_carrier M -> Prop) c := match tags with
  | [] => P c | t::ts => exists b, eas_prefix M rho (true::tree_bits t) b c /\
      eas_tagged_values M rho ts P b end.

Section NativeShapes.
Context (M : ea_rel_structure) (classic : forall P : Prop, ~~P -> P)
  (HM : er_model M).
Let A := er_model_algebra M HM.

Theorem eas_fork_values_proper a b c a' b' c' :
  er_equality M a a' -> er_equality M b b' -> er_equality M c c' ->
  (eas_fork_values M a b c <-> eas_fork_values M a' b' c').
Proof.
  intros Ea Eb Ec. pose (rho := enc_values M [a;b;c]). pose (tau := enc_values M [a';b';c']).
  rewrite <- (eas_fork_values_denote M classic HM rho (Var 0) (Var 1) (Var 2) a b c
    ltac:(enc_eval A) ltac:(enc_eval A) ltac:(enc_eval A)),
    <- (eas_fork_values_denote M classic HM tau (Var 0) (Var 1) (Var 2) a' b' c'
    ltac:(enc_eval A) ltac:(enc_eval A) ltac:(enc_eval A)).
  apply er_formula_valuation_proper; [exact A|]. intros [|[|[|i]]]; assumption || apply er_eq_refl, A.
Qed.

Lemma eas_pattern_values_header rho tag p values numbers c :
  eas_pattern_values M (EAPFork (EAPFixed tag) p) values numbers c <->
  exists b, eas_prefix M rho (true::tree_bits tag) b c /\ eas_pattern_values M p values numbers b.
Proof.
  cbn [eas_pattern_values]. split.
  - intros (a & b & Ha & Hb & Hfork & Htag & Hp). exists b. split; [|exact Hp].
    apply (proj1 (eas_fork_values_fixed_prefix M classic HM rho (tree_bits tag) a b c
      (proj2 (eana_literal_denote M HM rho (word_code (tree_bits tag)) a) Htag))), Hfork.
  - intros [b [Hprefix Hp]]. destruct (er_term_total M A rho (eap_literal (word_code (tree_bits tag)))) as [a Ha].
    pose proof (proj2 (eas_fork_values_fixed_prefix M classic HM rho (tree_bits tag) a b c Ha) Hprefix) as Hfork.
    destruct (eas_fork_values_bounds M classic HM a b c Hfork) as [Hac Hbc].
    exists a,b. split; [exact Hac|]. split; [exact Hbc|]. split; [exact Hfork|]. split; [|exact Hp].
    exact (proj1 (eana_literal_denote M HM rho (word_code (tree_bits tag)) a) Ha).
Qed.

Theorem eas_pattern_values_tags rho tags p values numbers c :
  eas_pattern_values M (eas_tagged_pattern tags p) values numbers c <->
  eas_tagged_values M rho tags (eas_pattern_values M p values numbers) c.
Proof.
  revert c. induction tags as [|tag tags IH]; intro c; cbn [eas_tagged_pattern eas_tagged_values]; [reflexivity|].
  rewrite (eas_pattern_values_header rho tag (eas_tagged_pattern tags p) values numbers c).
  setoid_rewrite IH. reflexivity.
Qed.

Lemma eas_pattern_pair_values values numbers c :
  eas_pattern_values M (EAPFork (EAPCode 0) (EAPCode 1)) values numbers c <->
  eas_fork_values M (values 0%nat) (values 1%nat) c.
Proof.
  cbn [eas_pattern_values]. split.
  - intros (a & b & Ha & Hb & Hfork & Ea & Eb).
    exact (proj1 (eas_fork_values_proper a b c (values 0%nat) (values 1%nat) c Ea Eb (er_eq_refl M A c)) Hfork).
  - intro H. destruct (eas_fork_values_bounds M classic HM (values 0%nat) (values 1%nat) c H) as [Ha Hb].
    exists (values 0%nat),(values 1%nat). repeat split; assumption || apply er_eq_refl, A.
Qed.

Lemma eas_tagged_values_ext rho tags (P Q : er_carrier M -> Prop) c :
  (forall x, P x <-> Q x) -> (eas_tagged_values M rho tags P c <-> eas_tagged_values M rho tags Q c).
Proof. intro E. revert c. induction tags; intro c; cbn [eas_tagged_values]; [apply E|]. setoid_rewrite IHtags. reflexivity. Qed.

Theorem eas_unary_shape rho tags a c :
  eas_unary_graph M (eas_tagged_pattern tags (EAPCode 0)) a c <->
  eas_tagged_values M rho tags (fun d => er_equality M d a) c.
Proof.
  destruct (er_zero_total M A) as [z Hz]. unfold eas_unary_graph, eap_unary_formula.
  rewrite (eas_pattern_values_denote M classic HM (enc_values M [a;c])
    (eas_tagged_pattern tags (EAPCode 0)) (fun _ => Var 0) (fun _ => zero)
    (fun _ => a) (fun _ => z) (Var 1) c ltac:(intro; cbn beta; enc_eval A) ltac:(intro; exact Hz) ltac:(enc_eval A)),
    (eas_pattern_values_tags rho tags (EAPCode 0) (fun _ => a) (fun _ => z) c). reflexivity.
Qed.

Theorem eas_binary_shape rho tags a b c :
  eas_binary_graph M (eas_tagged_pattern tags (EAPFork (EAPCode 0) (EAPCode 1))) a b c <->
  eas_tagged_values M rho tags (fun d => eas_fork_values M a b d) c.
Proof.
  destruct (er_zero_total M A) as [z Hz]. unfold eas_binary_graph, eap_binary_formula.
  rewrite (eas_pattern_values_denote M classic HM (enc_values M [a;b;c])
    (eas_tagged_pattern tags (EAPFork (EAPCode 0) (EAPCode 1)))
    (fun i => match i with O => Var 0 | _ => Var 1 end) (fun _ => zero)
    (fun i => match i with O => a | _ => b end) (fun _ => z) (Var 2) c
    ltac:(intros [|i]; cbn beta iota; enc_eval A) ltac:(intro; exact Hz) ltac:(enc_eval A)),
    (eas_pattern_values_tags rho tags (EAPFork (EAPCode 0) (EAPCode 1))
      (fun i => match i with O => a | _ => b end) (fun _ => z) c).
  apply eas_tagged_values_ext. intro d. apply eas_pattern_pair_values.
Qed.

Theorem eas_variable_shape rho n c : eas_var_graph M n c <->
  eas_tagged_values M rho [Atom 0] (fun d => eana_atom M n d) c.
Proof.
  destruct (er_term_total M A (enc_values M [n;c]) (eap_literal 4%N)) as [four Hfour].
  unfold eas_var_graph, eap_h_var_formula.
  rewrite (eas_pattern_values_denote M classic HM (enc_values M [n;c]) eap_var_pattern
    (fun _ => eap_literal 4%N) (fun _ => Var 0) (fun _ => four) (fun _ => n) (Var 1) c
    ltac:(intro; exact Hfour) ltac:(intro; cbn beta; enc_eval A) ltac:(enc_eval A)).
  exact (eas_pattern_values_tags rho [Atom 0] (EAPNatural 0) (fun _ => four) (fun _ => n) c).
Qed.

End NativeShapes.
Print Assumptions eas_unary_shape.
Print Assumptions eas_binary_shape.
Print Assumptions eas_variable_shape.
