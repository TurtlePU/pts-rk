(** Faithful concrete data for represented checker-clause operations.
    Sources, residual expressions and claimed answers remain syntax data.
    Every actual clause is compiled, preserving head/premise order and
    duplicates.  No checker result, model or rejection filters the input.
    Graph construction from a represented source budget remains external. *)
From Stdlib Require Import Lists.List Bool.Bool Arith.PeanoNat Lia.
From Equations Require Import Equations.
From PTSrk Require Import -(notations) Syntax.
From PTSrk Require Import Context Typing Ranks Reduction AbstractRewriting Congruence DefEq.
From Interpretation_of_R Require Import DirectRCommonCodes DirectRKernel DirectRStructural.
From PTSrk.Combinatory Require Import GuardedFiniteSupport.
From PTSrk.SelfConsistency Require Import StructuralCodes InternalCarrier FiniteCodeFragments
  CheckerResourceBounds CheckerHornGraph FiniteCheckerInterpretation RepresentedCheckerClauses
  RawDictionaryInterface.
Import ListNotations.

Module CheckerClauseRealization.
Import CommonCodes DirectRKernel.Core Structural.
Module C := CheckerHornGraph.CheckerHornGraph.
Module J := FiniteCheckerInterpretation.FiniteCheckerInterpretation.
Module B := CheckerResourceBounds.CheckerResourceBounds.
Module IC := InternalCarrier.InternalCarrier.
Module S := GuardedFiniteSupport.GuardedFiniteSupport.
Module R := RepresentedCheckerClauses.RepresentedCheckerClauses.
Module D := RawDictionaryInterface.RawDictionaryInterface.
Local Notation Typed := (@typ nat RankSorts _).

Definition bool_data (b : bool) : code := Atom (if b then POne else NZero).
Definition atom_data (a : C.Atom) : code := match a with
  | C.Eval e b => Pair (Atom TSort) (Pair (B.expression_data e) (bool_data b))
  | C.RawQuery q b => Pair (Atom TVar) (Pair q (bool_data b))
  | C.BottomQuery q b => Pair (Atom TPi) (Pair q (bool_data b))
  end.
Theorem bool_data_injective b c : bool_data b = bool_data c -> b = c.
Proof. destruct b,c; unfold bool_data; cbn; intro H; try reflexivity; discriminate. Qed.
Theorem atom_data_injective a a' : atom_data a = atom_data a' -> a = a'.
Proof.
  destruct a as [e b|q b|q b], a' as [f c|r c|r c]; cbn [atom_data];
    intro H; try discriminate.
  - injection H as He Hb. apply B.expression_data_injective in He.
    apply (f_equal Atom) in Hb; apply bool_data_injective in Hb; now subst.
  - injection H as Hq Hb. apply (f_equal Atom) in Hb.
    apply bool_data_injective in Hb; now subst.
  - injection H as Hq Hb. apply (f_equal Atom) in Hb.
    apply bool_data_injective in Hb; now subst.
Qed.

Definition quote_atom a := IC.quote (atom_data a).
Theorem quote_atom_typed a : Typed ε (quote_atom a) IC.carrier.
Proof. apply IC.quote_typed. Qed.
Theorem quote_atom_generated a :
  Typed ε (IC.generation (atom_data a)) (app IC.good (quote_atom a)).
Proof. apply IC.generation_typed. Qed.
Theorem quote_atom_injective a b : quote_atom a = quote_atom b -> a = b.
Proof. intro H; apply atom_data_injective,IC.quote_injective,H. Qed.
Theorem raw_source_injective q r b c :
  quote_atom (C.RawQuery q b) = quote_atom (C.RawQuery r c) -> q = r /\ b = c.
Proof. intro H; apply quote_atom_injective in H; now inversion H. Qed.
Theorem bottom_source_injective q r b c :
  quote_atom (C.BottomQuery q b) = quote_atom (C.BottomQuery r c) -> q = r /\ b = c.
Proof. intro H; apply quote_atom_injective in H; now inversion H. Qed.

Definition bounded (c : C.Clause) : Prop := length (fst c) <= 2.
Theorem local_bounded e : Forall bounded (C.local_clauses e).
Proof. destruct e; cbn [C.local_clauses C.both_clause bounded]; repeat constructor. Qed.
Theorem expression_bounded e : Forall bounded (C.expression_clauses e).
Proof.
  induction e; cbn [C.expression_clauses]; rewrite Forall_app;
    split; try apply local_bounded; try constructor.
  now apply Forall_app.
Qed.
Theorem roots_bounded q : Forall bounded (C.roots q).
Proof. cbn [C.roots C.raw_bridge C.bottom_bridge bounded]; repeat constructor. Qed.
Theorem entry_bounded q : Forall bounded (C.entry q).
Proof. unfold C.entry; rewrite !Forall_app; repeat split;
  auto using expression_bounded,roots_bounded. Qed.
Theorem clauses_bounded b : Forall bounded (C.clauses b).
Proof.
  unfold C.clauses; apply Forall_forall; intros c HC.
  apply in_flat_map in HC as [q [_ HC]].
  exact (proj1 (Forall_forall _ _) (entry_bounded q) c HC).
Qed.

(** The premise bound is proved from all local graph constructors.  There is
    no truncation/default for clauses with more than two premises. *)
Definition compile_clause (c : C.Clause) (H : bounded c) : R.Clause code.
Proof.
  destruct c as [ps h]; destruct ps as [|p ps].
  - exact (R.Fact (atom_data h)).
  - destruct ps as [|q ps].
    + exact (R.Unary (atom_data p) (atom_data h)).
    + destruct ps as [|r ps].
      * exact (R.Binary (atom_data p) (atom_data q) (atom_data h)).
      * exfalso; unfold bounded in H; cbn in H; lia.
Defined.

Definition unpack (c : R.Clause code) : list code * code := match c with
  | R.Fact h => ([],h)
  | R.Unary p h => ([p],h)
  | R.Binary p q h => ([p;q],h)
  end.
Theorem compile_clause_exact c H :
  unpack (compile_clause c H) = S.map_clause atom_data c.
Proof.
  destruct c as [ps h]; destruct ps as [|p [|q [|r ps]]];
    try reflexivity. exfalso; unfold bounded in H; cbn in H; lia.
Qed.
Theorem compile_clause_atoms c H :
  R.atoms (compile_clause c H) = map atom_data (snd c :: fst c).
Proof.
  destruct c as [ps h]; destruct ps as [|p [|q [|r ps]]];
    try reflexivity. exfalso; unfold bounded in H; cbn in H; lia.
Qed.
Lemma map_atoms_injective xs ys : map atom_data xs = map atom_data ys -> xs = ys.
Proof.
  revert ys; induction xs as [|x xs IH]; intros [|y ys] H;
    cbn in H; try discriminate; [reflexivity|].
  injection H as Hxy Hxs; apply atom_data_injective in Hxy.
  apply IH in Hxs; now subst.
Qed.
Theorem compile_clause_injective c d Hc Hd :
  compile_clause c Hc = compile_clause d Hd -> c = d.
Proof.
  intro H; apply (f_equal unpack) in H; rewrite !compile_clause_exact in H.
  destruct c as [ps h], d as [qs k]; unfold S.map_clause in H; cbn in H.
  injection H as Hps Hh; apply map_atoms_injective in Hps.
  apply atom_data_injective in Hh; now subst.
Qed.

Fixpoint compile_clauses (cs : list C.Clause) (H : Forall bounded cs) : list (R.Clause code) :=
  match cs as ds return Forall bounded ds -> list (R.Clause code) with
  | [] => fun _ => []
  | c :: ds => fun HD => compile_clause c (Forall_inv HD) ::
      compile_clauses ds (Forall_inv_tail HD)
  end H.
Theorem compile_clauses_exact cs : forall H,
  map unpack (compile_clauses cs H) = map (S.map_clause atom_data) cs.
Proof. induction cs; intro H; cbn; [reflexivity|].
  now rewrite compile_clause_exact,IHcs. Qed.
Theorem compile_support cs : forall H,
  R.support_of (compile_clauses cs H) =
  map atom_data (flat_map (fun c => snd c :: fst c) cs).
Proof.
  unfold R.support_of; induction cs as [|c cs IH]; intro H;
    cbn [compile_clauses flat_map map].
  - reflexivity.
  - rewrite compile_clause_atoms,IH,map_app; reflexivity.
Qed.
Definition compiled b := compile_clauses (C.clauses b) (clauses_bounded b).
Theorem compiled_exact b : map unpack (compiled b) = map (S.map_clause atom_data) (C.clauses b).
Proof. apply compile_clauses_exact. Qed.
Theorem support_exact b : atom_data J.seed :: R.support_of (compiled b) =
  map atom_data (J.support b).
Proof.
  unfold compiled; rewrite compile_support.
  unfold J.support,S.support,S.support_tail; cbn [concat map]; now rewrite app_nil_r.
Qed.

(** Quotation preserves the native clause data, including the complete raw
    source fields.  Only the clause list is constructed externally; its
    support is computed by the single original-PTS term [R.support]. *)
Definition term_clause (c : R.Clause code) : R.Clause closed_term := match c with
  | R.Fact h => R.Fact (IC.quote h)
  | R.Unary p h => R.Unary (IC.quote p) (IC.quote h)
  | R.Binary p q h => R.Binary (IC.quote p) (IC.quote q) (IC.quote h)
  end.
Theorem term_clause_atoms c : R.atoms (term_clause c) = map IC.quote (R.atoms c).
Proof. destruct c; reflexivity. Qed.
Theorem term_clause_typed c :
  Forall (fun x => Typed ε x R.raw) (R.atoms (term_clause c)).
Proof.
  rewrite term_clause_atoms; apply Forall_map,Forall_forall.
  intros x _; apply IC.quote_typed.
Qed.
Theorem term_clause_injective c d : term_clause c = term_clause d -> c = d.
Proof.
  destruct c,d; cbn [term_clause]; intro H; try discriminate;
    injection H; intros; repeat match goal with
    | H : IC.quote _ = IC.quote _ |- _ => apply IC.quote_injective in H
    end; now subst.
Qed.
Definition app_left {n} (t : Term nat n) := match t with app f _ => f | _ => t end.
Definition app_right {n} (t : Term nat n) := match t with app _ a => a | _ => t end.
Definition clause_shape {n} (t : Term nat n) := match t with
  | app f _ => match f with
    | app g _ => match g with app _ _ => 3 | _ => 2 end
    | _ => 1 end
  | _ => 0 end.
Theorem quote_clause_syntax_injective {n} (c d : R.Clause (Term nat n)) :
  R.quote_clause c = R.quote_clause d -> c = d.
Proof.
  intro H; pose proof (f_equal clause_shape H) as HS.
  pose proof (f_equal app_right H) as H0.
  pose proof (f_equal (fun t => app_right (app_left t)) H) as H1.
  pose proof (f_equal (fun t => app_right (app_left (app_left t))) H) as H2.
  destruct c,d; change (1=1) in HS || change (1=2) in HS ||
    change (1=3) in HS || change (2=1) in HS || change (2=2) in HS ||
    change (2=3) in HS || change (3=1) in HS || change (3=2) in HS || change (3=3) in HS;
    try discriminate HS;
    cbv beta iota delta [R.quote_clause R.fact R.unary R.binary app_left app_right] in H0,H1,H2;
    now subst.
Qed.
Theorem quote_list_syntax_injective {n} r (E : Term nat n) xs ys :
  R.quote_list r E xs = R.quote_list r E ys -> xs = ys.
Proof.
  revert ys; induction xs as [|x xs IH]; intros [|y ys] H;
    cbn [R.quote_list R.nil_at R.cons_at] in H; try discriminate; [reflexivity|].
  injection H as Hxy Htail; apply IH in Htail; now subst.
Qed.
Theorem quote_clauses_syntax_injective {n} (cs ds : list (R.Clause (Term nat n))) :
  R.quote_clauses cs = R.quote_clauses ds -> cs = ds.
Proof.
  unfold R.quote_clauses; intro H; apply quote_list_syntax_injective in H.
  revert ds H; induction cs as [|c cs IH]; intros [|d ds] H;
    cbn in H; try discriminate; [reflexivity|].
  injection H as Hcd Htail; apply quote_clause_syntax_injective in Hcd.
  apply IH in Htail; now subst.
Qed.
Theorem term_clauses_injective cs ds : map term_clause cs = map term_clause ds -> cs = ds.
Proof.
  revert ds; induction cs as [|c cs IH]; intros [|d ds] H;
    cbn in H; try discriminate; [reflexivity|].
  injection H as Hcd Htail; apply term_clause_injective in Hcd.
  apply IH in Htail; now subst.
Qed.
Theorem compile_clauses_injective cs ds : forall Hcs Hds,
  compile_clauses cs Hcs = compile_clauses ds Hds -> cs = ds.
Proof.
  revert ds; induction cs as [|c cs IH]; intros [|d ds] Hcs Hds H;
    cbn [compile_clauses] in H; try discriminate; [reflexivity|].
  injection H as Hcd Htail; apply compile_clause_injective in Hcd.
  apply IH in Htail; now subst.
Qed.

Definition quote_graph cs H := R.quote_clauses (map term_clause (compile_clauses cs H)).
Theorem quote_graph_typed cs H : Typed ε (quote_graph cs H) (R.list_at 4 R.clause_at).
Proof.
  apply R.quote_clauses_typed,Forall_map,Forall_forall.
  intros c _; apply term_clause_typed.
Qed.
Theorem quote_graph_injective cs ds Hcs Hds :
  quote_graph cs Hcs = quote_graph ds Hds -> cs = ds.
Proof.
  intro H; apply quote_clauses_syntax_injective in H.
  apply term_clauses_injective in H; now apply compile_clauses_injective in H.
Qed.
Definition quoted b := quote_graph (C.clauses b) (clauses_bounded b).
Theorem quoted_typed b : Typed ε (quoted b) (R.list_at 4 R.clause_at).
Proof. apply quote_graph_typed. Qed.
Definition extracted_support b :=
  R.cons_at 2 R.raw (quote_atom J.seed) (R.support_at (quoted b)).
Theorem extracted_support_typed b :
  Typed ε (extracted_support b) (R.list_at 2 R.raw).
Proof.
  apply R.cons_at_typed; [now left|apply R.raw_sorted|apply quote_atom_typed|].
  apply R.support_application,quoted_typed.
Qed.
Theorem quoted_support_exact b :
  quote_atom J.seed :: R.support_of (map term_clause (compiled b)) =
  map quote_atom (J.support b).
Proof.
  assert (H : forall cs, R.support_of (map term_clause cs) = map IC.quote (R.support_of cs)).
  { unfold R.support_of; induction cs as [|c cs IH]; [reflexivity|].
    cbn [map flat_map]; rewrite term_clause_atoms,IH,map_app; reflexivity. }
  rewrite H; change (map IC.quote (atom_data J.seed :: R.support_of (compiled b)) =
    map quote_atom (J.support b)).
  rewrite support_exact,map_map; reflexivity.
Qed.

Theorem extracted_support_equiv b : extracted_support b =ᵝ
  R.quote_list 2 R.raw (map quote_atom (J.support b)).
Proof.
  rewrite <- quoted_support_exact; cbn [R.quote_list].
  unfold extracted_support,quoted,quote_graph,R.cons_at.
  apply beta_app; [reflexivity|apply R.support_quote_equiv].
Qed.
Theorem extracted_support_dispatch_beta b T s z :
  reduces_to nat 0 (R.NB.apply_spine (extracted_support b) [T;s;z])
    (R.prepend s (map quote_atom (J.support b)) z).
Proof.
  rewrite <- quoted_support_exact; cbn [R.prepend fold_right].
  unfold extracted_support; eapply rtc_trans; [apply R.list_cons_beta|].
  apply (@app_cong_r nat (reduces_to nat) _); apply R.support_dispatch_quote_beta.
Qed.

(** These certificates establish membership in the computed dictionary,
    not acceptance or soundness of a represented source proof. *)
Definition support_guard b i := D.quote_guard R.raw (map quote_atom (J.support b)) i.
Theorem support_guard_typed b i a : nth_error (J.support b) i = Some a ->
  Typed ε (support_guard b i) (D.guard_at R.raw (extracted_support b) (quote_atom a)).
Proof.
  intro HI; apply D.quote_guard_convert_typed.
  - apply R.raw_sorted.
  - apply Forall_map,Forall_forall; intros x _; apply quote_atom_typed.
  - apply extracted_support_typed.
  - symmetry; apply extracted_support_equiv.
  - rewrite nth_error_map,HI; reflexivity.
Qed.
Lemma lookup_nth_error X (xs : list X) (i : Fin (length xs)) :
  nth_error xs (fin_number i) = Some (S.C.lookup xs i).
Proof.
  induction xs as [|x xs IH]; dependent elimination i;
    cbn [S.C.lookup fin_match fin_number nth_error]; auto.
Qed.
Theorem support_index_nth_error b a : In a (J.support b) ->
  nth_error (J.support b) (fin_number (J.index b a)) = Some a.
Proof.
  intro HA; rewrite lookup_nth_error.
  change (Some (J.reify b (J.index b a)) = Some a).
  now rewrite J.index_roundtrip.
Qed.
Definition query_guard b a := support_guard b (fin_number (J.index b a)).
Theorem query_guard_typed b a : In a (J.support b) ->
  Typed ε (query_guard b a) (D.guard_at R.raw (extracted_support b) (quote_atom a)).
Proof. intro HA; apply support_guard_typed,support_index_nth_error,HA. Qed.
Theorem raw_query_guard_typed b q answer : In q (codes b) ->
  Typed ε (query_guard b (C.RawQuery q answer))
    (D.guard_at R.raw (extracted_support b) (quote_atom (C.RawQuery q answer))).
Proof. intro HQ; apply query_guard_typed,J.raw_supported,HQ. Qed.
Theorem bottom_query_guard_typed b q answer : In q (codes b) ->
  Typed ε (query_guard b (C.BottomQuery q answer))
    (D.guard_at R.raw (extracted_support b) (quote_atom (C.BottomQuery q answer))).
Proof. intro HQ; apply query_guard_typed,J.bottom_supported,HQ. Qed.

End CheckerClauseRealization.
