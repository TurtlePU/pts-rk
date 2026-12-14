From Stdlib Require Import Lists.List NArith.NArith Arith.Wf_nat Arith.PeanoNat micromega.Lia.
From PTSrk.Combinatory Require Import MM0FiniteSignature MM0FiniteAxioms MM0SyntaxSoundness
  MM0ComputationalAdequacy.
From PTSrk.MM0Compiler.Binary Require Import Raw Symbols Arena.
From PTSrk.MM0Compiler.Binary Require Emit RawRules Depth.
Import ListNotations MM0FiniteSignature MM0FiniteAxioms MM0SyntaxSoundness.
Local Open Scope bool_scope.

Definition instance rho v := match v with object e => object (substitute rho e)
  | judgment a => judgment (substitute_atom rho a) end.
Definition denotes t v := prepared t /\ meaning_of t = Some v.

Definition collect {T} (f:T->option meaning) := fold_right
  (fun t rest => match f t, rest with Some (object e),Some es=>Some(e::es)|_,_=>None end) (Some []).
Lemma collected {T} (f:T->option meaning) xs es : collect f xs=Some es <->
  Forall2 (fun t e => f t=Some (object e)) xs es.
Proof. revert es; induction xs; intros es; split; intros H.
  - inversion H; constructor.
  - inversion H; reflexivity.
  - cbn [collect fold_right] in H; fold (collect f xs) in H.
    destruct (f a) as [[e|j]|] eqn:E; try discriminate.
    destruct (collect f xs) as [ys|] eqn:Y; try discriminate. injection H as <-; constructor; auto; now apply IHxs.
  - inversion H; subst. cbn [collect fold_right]; fold (collect f xs); rewrite H2. now apply IHxs in H4; rewrite H4.
Qed.

(** Check open physical statements before instantiating their typed parameters.
    The same argument applies to a definition body exposed by Unfold. *)
Fixpoint infer env t :=
  match t with param i => option_map (fun _ : Sort => object (EVar i)) (nth_error env i)
  | Raw.node id xs => match collect (infer env) xs with None => None | Some es =>
    if arguments_sorted env es (inputs id) then make id es else None end end.

Lemma make_instance id es v : make id es=Some v -> forall rho,
  make id (map (substitute rho) es)=Some (instance rho v).
Proof. unfold make. destruct (predicate id) as [p|]; [intros [= <-]; reflexivity|].
  destruct id as [|p]; [|repeat match goal with |- context [match ?p with xI _ => _ | _ => _ end] => destruct p end];
  repeat match goal with |- context [match ?es with [] => _ | _ => _ end] => destruct es as [|? es] end;
  intros; try discriminate; match goal with H : _ = Some _ |- _ => inversion H; reflexivity end.
Qed.
Lemma node_denotes id xs es v : Forall2 (fun t e => denotes t (object e)) xs es ->
  expansion id es=Some v -> denotes (Raw.node id xs) v.
Proof. intros H V; assert (M:Forall2 (fun t e=>meaning_of t=Some (object e)) xs es).
  { eapply grow_list; [|exact H]; intros x y [_ Y]; exact Y. }
  split; [econstructor; [|exact M|exact V]|eapply node_meaning; eauto].
  clear V M; induction H as [|x e xs es [A B] _ IH]; constructor; auto.
Qed.

Definition realization vars env rho := ClosedSubstitution vars rho /\
  forall i s, nth_error vars i=Some s -> denotes (nth i env (param i)) (object (rho i)).
Lemma instantiate_typed vars env rho : realization vars env rho ->
  forall t v, infer vars t=Some v -> denotes (instantiate env t) (instance rho v).
Proof. intros [Sorts Env] t; induction t as [t IH] using (well_founded_induction (well_founded_ltof _ Depth.weight)); destruct t as [i|id xs]; intro v; cbn [infer instantiate].
  - destruct (nth_error vars i) eqn:E; intros [= <-]; eauto.
  - destruct (collect (infer vars) xs) as [es|] eqn:G; [|discriminate].
    destruct (arguments_sorted vars es (inputs id)) eqn:S; [|discriminate]. intro V.
    apply node_denotes with (es:=map (substitute rho) es).
    + assert (Sub:forall x, In x xs -> forall a, infer vars x=Some (object a) -> denotes (instantiate env x) (object (substitute rho a))) by (intros x X; exact (fun a=>IH x (Depth.child id xs x X) (object a))). clear IH V S; apply collected in G. induction G; cbn [map]; constructor.
      * exact (Sub x (or_introl eq_refl) y H).
      * apply IHG. intros u U; apply Sub; now right.
    + unfold expansion. assert (B: arguments_sorted [] (map (substitute rho) es) (inputs id)=true).
      { clear V G; apply arguments_sorted_exact in S; apply arguments_sorted_exact; induction S;
        cbn [map]; constructor; eauto using substitution_preserves_sort. }
      rewrite B; now apply make_instance.
Qed.

Definition rule_ok name r :=
  let a:=axiom_rule name in let env:=variables a in
  infer env (result r)=Some (judgment (conclusion a)) /\
  Forall2 (fun t g=>infer env t=Some (judgment g)) (assumptions r) (premises a).
Theorem rule_sorts : Forall2 rule_ok all_axioms RawRules.rules.
Proof. repeat constructor. Qed.

Lemma canonical e ty : SortedExpr [] e ty -> denotes (Emit.raw_expr e) (object e).
Proof. remember (@nil Sort) as ctx; intro D; induction D; subst; try solve [destruct i; discriminate].
  all: repeat match goal with H : []=[] -> _ |- _ => specialize (H eq_refl) end.
  all: cbn [Emit.raw_expr]; eapply node_denotes;
    [repeat first [apply Forall2_cons; [eassumption|] | apply Forall2_nil]|
     unfold expansion; cbn [inputs predicate]; match goal with |- context [arguments_sorted [] ?es ?ts] =>
       assert (B:arguments_sorted [] es ts = true) by
         (apply arguments_sorted_exact; repeat constructor; assumption); rewrite B; reflexivity end].
Qed.

Definition arguments := MM0ComputationalAdequacy.arguments.
Lemma realize vars xs es : Forall2 (fun t e=>denotes t (object e)) xs es ->
  arguments_sorted [] es vars=true -> realization vars xs (arguments es).
Proof. intros H S; apply arguments_sorted_exact in S. split.
  - now apply MM0ComputationalAdequacy.arguments_sorted.
  - intros i ty E. assert (L:i<length es).
    { apply Forall2_length in S; rewrite S; apply nth_error_Some; congruence. }
    clear S E; generalize (param i); revert xs es H L; induction i; intros [|x xs] [|e es] H L d; inversion H; subst;
      cbn in L|-*; try lia; auto. apply IHi; auto; lia.
Qed.

Lemma realize_source vars es : arguments_sorted [] es vars=true ->
  realization vars (map Emit.raw_expr es) (arguments es).
Proof. intro S; apply realize; auto. apply arguments_sorted_exact in S.
  induction S; cbn; constructor; eauto using canonical.
Qed.

Lemma numbers es : map (arguments es) (seq 0 (length es))=es.
Proof. apply nth_error_ext; intro i. rewrite nth_error_map,nth_error_seq.
  destruct (Nat.ltb i (length es)) eqn:L.
  - apply Nat.ltb_lt in L; cbn. destruct (nth_error es i) as [e|] eqn:E.
    + unfold arguments,MM0ComputationalAdequacy.arguments; now rewrite (nth_error_nth _ _ _ E).
    + apply nth_error_None in E; lia.
  - apply Nat.ltb_ge in L; symmetry; now apply nth_error_None.
Qed.

Lemma expand_node id xs body es v : RawRules.definition id=Some body ->
  Forall2 (fun t e=>denotes t (object e)) xs es ->
  expansion id es=Some v -> denotes (instantiate xs body) v.
Proof.
  intros D H; unfold expansion; destruct (arguments_sorted [] es (inputs id)) eqn:S; [|discriminate].
  intro V. assert (L:length es=length (inputs id)) by (apply arguments_sorted_exact,Forall2_length in S; exact S).
  assert (cal : exists u, infer (inputs id) body=Some u /\
    make id (map EVar (seq 0 (length (inputs id))))=Some u).
  { unfold RawRules.definition in D. destruct id as [|p]; [discriminate|].
    repeat match type of D with context [match ?p with xI _ => _ | _ => _ end] => destruct p end;
      try discriminate; injection D as <-; eexists; split; reflexivity. }
  destruct cal as [u [U A]]. pose proof (make_instance _ _ _ A (arguments es)) as B.
  rewrite map_map,<-L in B; change (make id (map (arguments es) (seq 0 (length es)))=Some (instance (arguments es) u)) in B.
  rewrite numbers,V in B; injection B as ->. eapply instantiate_typed; [apply realize; eauto|exact U].
Qed.

Lemma unfold_ready t u v : Depth.unfold_head t=Some u -> denotes t v -> denotes u v.
Proof. intros D [P M]; inversion P as [id xs es v' L B A]; subst.
  cbn [Depth.unfold_head] in D. destruct (RawRules.definition id) eqn:E; [|discriminate].
  injection D as <-. rewrite (node_meaning _ _ _ _ B A) in M; injection M as <-.
  eapply expand_node; [exact E| |exact A].
  clear -L B. induction B; inversion L; subst; constructor; auto; split; auto.
Qed.

Print Assumptions instantiate_typed.
Print Assumptions unfold_ready.
