(** A concrete fixed-rank operation on represented checker clauses.
    Clauses have zero, one, or two premises; their endpoints are original raw
    tree values.  Support extraction is an actual PTS fold over an arbitrary
    represented clause list, not an externally computed support table.
    It retains duplicates, with each head preceding its premises.  Formation
    does not assert canonicity, source-checker fidelity, or Bottom rejection. *)
From Stdlib Require Import Lists.List Arith.PeanoNat.
From PTSrk Require Import -(notations) Syntax.
From PTSrk Require Import Context Typing Ranks Reduction AbstractRewriting Congruence DefEq.
From Interpretation_of_R Require Import DirectRCommonCodes DirectRKernel DirectRStructural DirectRCheck.
From PTSrk.SelfConsistency Require Import InternalCarrier NamedTemplates NamedBeta.
Import ListNotations.

Module RepresentedCheckerClauses.
Import CommonCodes DirectRKernel.Core Structural.
Module IC := InternalCarrier.InternalCarrier.
Module NT := NamedTemplates.NamedTemplates.
Module NB := NamedBeta.NamedBeta.
Local Notation Typed := (@typ nat RankSorts _).

(** One shared list representation, instantiated at exact element ranks two
    and four.  These are separate checked ranks, never a cumulativity step. *)
Definition list_named E := NPi 10 (NSort 0)
  (nArrow (nArrow E (nArrow (NVar 10) (NVar 10))) (nArrow (NVar 10) (NVar 10))).
Definition list_type r := close (NLam 0 (NSort r) (list_named (NVar 0))) eq_refl.
Definition List r E := NApp (NClosed (list_type r)) E.
Definition nil_fields r := [(0,NSort r); (10,NSort 0);
  (11,nArrow (NVar 0) (nArrow (NVar 10) (NVar 10))); (12,NVar 10)].
Definition nil r := close (nlams (nil_fields r) (NVar 12)) eq_refl.
Definition Nil r E := NApp (NClosed (nil r)) E.
Definition cons_fields r := [(0,NSort r); (2,NVar 0); (1,List r (NVar 0));
  (10,NSort 0); (11,nArrow (NVar 0) (nArrow (NVar 10) (NVar 10))); (12,NVar 10)].
Definition cons_body := napps (NVar 11) [NVar 2;napps (NVar 1) [NVar 10;NVar 11;NVar 12]].
Definition cons r := close (nlams (cons_fields r) cons_body) eq_refl.
Definition Cons r E x L := napps (NClosed (cons r)) [E;x;L].
Definition nil_type r := close (NPi 0 (NSort r) (List r (NVar 0))) eq_refl.
Definition cons_type r := close
  (npis [(0,NSort r);(2,NVar 0);(1,List r (NVar 0))] (List r (NVar 0))) eq_refl.
Theorem list_type_sorted r : r=2 \/ r=4 -> Typed ε (list_type r) (Arrow (𝓤 r) (𝓤 (r+2))).
Proof. intros [-> | ->]; RkCheck.certify_with 256. Qed.
Theorem nil_typed r : r=2 \/ r=4 -> Typed ε (nil r) (nil_type r).
Proof. intros [-> | ->]; RkCheck.certify_with 256. Qed.
Theorem cons_typed r : r=2 \/ r=4 -> Typed ε (cons r) (cons_type r).
Proof. intros [-> | ->]; RkCheck.certify_with 512. Qed.

Definition A := NClosed IC.carrier.
Definition clause_fields := [(10,NSort 0);(11,nArrow A (NVar 10));
  (12,nArrow A (nArrow A (NVar 10)));(13,nArrow A (nArrow A (nArrow A (NVar 10))))].
Definition clause := close (npis clause_fields (NVar 10)) eq_refl.
Definition C := NClosed clause.
Definition clause0 := close (nlams ([(0,A)]++clause_fields) (NApp (NVar 11) (NVar 0))) eq_refl.
Definition clause1 := close (nlams ([(0,A);(1,A)]++clause_fields) (napps (NVar 12) [NVar 0;NVar 1])) eq_refl.
Definition clause2 := close (nlams ([(0,A);(1,A);(2,A)]++clause_fields) (napps (NVar 13) [NVar 0;NVar 1;NVar 2])) eq_refl.
Definition raw_list := close (List 2 A) eq_refl.
Definition clause_list := close (List 4 C) eq_refl.
Theorem clause_sorted : Typed ε clause (𝓤 4).
Proof. RkCheck.certify_with 256. Qed.
Theorem raw_list_sorted : Typed ε raw_list (𝓤 4).
Proof. RkCheck.certify_with 256. Qed.
Theorem clause_list_sorted : Typed ε clause_list (𝓤 6).
Proof. RkCheck.certify_with 256. Qed.
Theorem clause0_typed : Typed ε clause0 (Arrow IC.carrier clause).
Proof. RkCheck.certify_with 512. Qed.
Theorem clause1_typed : Typed ε clause1 (Arrow IC.carrier (Arrow IC.carrier clause)).
Proof. RkCheck.certify_with 512. Qed.
Theorem clause2_typed : Typed ε clause2 (Arrow IC.carrier (Arrow IC.carrier (Arrow IC.carrier clause))).
Proof. RkCheck.certify_with 512. Qed.

Definition raw_step := nArrow A (nArrow (NVar 10) (NVar 10)).
Definition support_step := nlams [(20,C);(21,NVar 10)]
  (napps (NVar 20) [NVar 10;
    NLam 30 A (napps (NVar 11) [NVar 30;NVar 21]);
    nlams [(30,A);(31,A)] (napps (NVar 11) [NVar 31;napps (NVar 11) [NVar 30;NVar 21]]);
    nlams [(30,A);(31,A);(32,A)] (napps (NVar 11)
      [NVar 32;napps (NVar 11) [NVar 30;napps (NVar 11) [NVar 31;NVar 21]]])]).
Definition support_body := napps (NVar 0) [NVar 10;support_step;NVar 12].
Definition support_fields := [(0,NClosed clause_list);(10,NSort 0);(11,raw_step);(12,NVar 10)].
Definition support := close (nlams support_fields support_body) eq_refl.
Definition support_type := Arrow clause_list raw_list.
Theorem support_type_sorted : Typed ε support_type (𝓤 7).
Proof. RkCheck.certify_with 1024. Qed.
Theorem support_typed : Typed ε support support_type.
Proof. RkCheck.certify_with 2048. Qed.

(** Scope-polymorphic, arbitrary-open applications of the actual programs. *)
Definition list_at {n} r (E : Term nat n) := app (lift_closed (list_type r)) E.
Definition nil_at {n} r (E : Term nat n) := app (lift_closed (nil r)) E.
Definition cons_at {n} r (E x L : Term nat n) := app (app (app (lift_closed (cons r)) E) x) L.
Definition raw {n} : Term nat n := lift_closed IC.carrier.
Definition clause_at {n} : Term nat n := lift_closed clause.
Definition fact {n} (h : Term nat n) := app (lift_closed clause0) h.
Definition unary {n} (p h : Term nat n) := app (app (lift_closed clause1) p) h.
Definition binary {n} (p q h : Term nat n) := app (app (app (lift_closed clause2) p) q) h.
Definition support_at {n} (cs : Term nat n) := app (lift_closed support) cs.
Lemma list_at_replace r m n (sigma : Fin m -> Term nat n) E :
  replace sigma (list_at r E) = list_at r (replace sigma E).
Proof. unfold list_at; cbn [replace]; now rewrite replace_lift_closed. Qed.
Lemma nil_at_replace r m n (sigma : Fin m -> Term nat n) E :
  replace sigma (nil_at r E) = nil_at r (replace sigma E).
Proof. unfold nil_at; cbn [replace]; now rewrite replace_lift_closed. Qed.
Lemma cons_at_replace r m n (sigma : Fin m -> Term nat n) E x L :
  replace sigma (cons_at r E x L) = cons_at r (replace sigma E) (replace sigma x) (replace sigma L).
Proof. unfold cons_at; cbn [replace]; now rewrite replace_lift_closed. Qed.
Theorem list_at_sorted {n} (G : Ctx nat n) r E : r=2 \/ r=4 -> Typed G E (𝓤 r) ->
  Typed G (list_at r E) (𝓤 (r+2)).
Proof. intros Hr HE; eapply arrow_application; [|exact HE].
  pose proof (lift_closed_typed G _ _ (list_type_sorted r Hr)) as H.
  unfold lift_closed at 2 in H; rewrite rename_arrow in H; exact H. Qed.
Theorem nil_at_typed {n} (G : Ctx nat n) r E : r=2 \/ r=4 -> Typed G E (𝓤 r) ->
  Typed G (nil_at r E) (list_at r E).
Proof.
  intros Hr HE; eapply application_as; [exact (lift_closed_typed G _ _ (nil_typed r Hr))|exact HE|].
  change (subst (list_at r (var fzero)) E = list_at r E).
  unfold subst; rewrite list_at_replace; reflexivity.
Qed.
Theorem cons_at_typed {n} (G : Ctx nat n) r E x L : r=2 \/ r=4 ->
  Typed G E (𝓤 r) -> Typed G x E -> Typed G L (list_at r E) -> Typed G (cons_at r E x L) (list_at r E).
Proof.
  intros Hr HE HX HL.
  assert (H0:Typed G (app (lift_closed (cons r)) E) (Arrow E (Arrow (list_at r E) (list_at r E)))).
  { eapply application_as; [exact (lift_closed_typed G _ _ (cons_typed r Hr))|exact HE|].
    change (subst (Arrow (var fzero) (Arrow (list_at r (var fzero)) (list_at r (var fzero)))) E =
      Arrow E (Arrow (list_at r E) (list_at r E))).
    rewrite subst_arrow,subst_arrow; unfold subst; rewrite !list_at_replace; reflexivity. }
  apply arrow_application with (A:=list_at r E); [|exact HL].
  apply arrow_application with (A:=E); assumption.
Qed.
Theorem raw_sorted {n} (G : Ctx nat n) : Typed G raw (𝓤 2).
Proof. exact (lift_closed_typed G _ _ IC.carrier_sorted). Qed.
Theorem clause_at_sorted {n} (G : Ctx nat n) : Typed G clause_at (𝓤 4).
Proof. exact (lift_closed_typed G _ _ clause_sorted). Qed.
Theorem fact_typed {n} (G : Ctx nat n) h : Typed G h raw -> Typed G (fact h) clause_at.
Proof. intro H; apply arrow_application with (A:=raw); [|exact H].
  pose proof (lift_closed_typed G _ _ clause0_typed) as H0.
  unfold lift_closed at 2 in H0; rewrite rename_arrow in H0; exact H0. Qed.
Theorem unary_typed {n} (G : Ctx nat n) p h :
  Typed G p raw -> Typed G h raw -> Typed G (unary p h) clause_at.
Proof. intros HP HH; apply arrow_application with (A:=raw); [|exact HH].
  apply arrow_application with (A:=raw); [|exact HP].
  pose proof (lift_closed_typed G _ _ clause1_typed) as H0.
  unfold lift_closed at 2 in H0; rewrite !rename_arrow in H0; exact H0. Qed.
Theorem binary_typed {n} (G : Ctx nat n) p q h :
  Typed G p raw -> Typed G q raw -> Typed G h raw -> Typed G (binary p q h) clause_at.
Proof. intros HP HQ HH; apply arrow_application with (A:=raw); [|exact HH].
  apply arrow_application with (A:=raw); [|exact HQ].
  apply arrow_application with (A:=raw); [|exact HP].
  pose proof (lift_closed_typed G _ _ clause2_typed) as H0.
  unfold lift_closed at 2 in H0; rewrite !rename_arrow in H0; exact H0. Qed.
Theorem support_application {n} (G : Ctx nat n) cs :
  Typed G cs (list_at 4 clause_at) -> Typed G (support_at cs) (list_at 2 raw).
Proof. intro H; eapply arrow_application; [|exact H].
  pose proof (lift_closed_typed G _ _ support_typed) as HS.
  unfold support_type,lift_closed at 2 in HS; rewrite rename_arrow in HS.
  exact HS. Qed.

Inductive Clause (X:Type) : Type := Fact : X -> Clause X | Unary : X -> X -> Clause X
  | Binary : X -> X -> X -> Clause X.
Arguments Fact {X} h.
Arguments Unary {X} p h.
Arguments Binary {X} p q h.
Definition atoms {X} (c:Clause X) : list X :=
  match c with Fact h => [h] | Unary p h => [h;p] | Binary p q h => [h;p;q] end.
Definition support_of {X} (cs:list (Clause X)) := flat_map atoms cs.
Definition quote_clause {n} (c:Clause (Term nat n)) : Term nat n :=
  match c with Fact h=>fact h | Unary p h=>unary p h | Binary p q h=>binary p q h end.
Fixpoint quote_list {n} r (E:Term nat n) (xs:list(Term nat n)) : Term nat n :=
  match xs with []=>nil_at r E | x::xs=>cons_at r E x (quote_list r E xs) end.
Definition quote_clauses {n} (cs:list(Clause(Term nat n))) := quote_list 4 clause_at (map quote_clause cs).
Theorem quote_clause_typed {n} (G:Ctx nat n) c :
  Forall (fun x=>Typed G x raw) (atoms c) -> Typed G (quote_clause c) clause_at.
Proof. destruct c; cbn [atoms quote_clause]; intro H;
  repeat match goal with H:Forall _ (_::_) |- _ => inversion H; clear H; subst end;
  auto using fact_typed,unary_typed,binary_typed. Qed.
Theorem quote_list_typed {n} (G:Ctx nat n) r E xs : r=2 \/ r=4 -> Typed G E (𝓤 r) ->
  Forall (fun x=>Typed G x E) xs -> Typed G (quote_list r E xs) (list_at r E).
Proof. intros Hr HE H; induction H; cbn [quote_list];
  [apply nil_at_typed|apply cons_at_typed]; assumption. Qed.
Theorem quote_clauses_typed {n} (G:Ctx nat n) cs :
  Forall (fun c=>Forall(fun x=>Typed G x raw)(atoms c)) cs ->
  Typed G (quote_clauses cs) (list_at 4 clause_at).
Proof. intro H; apply quote_list_typed; [now right|apply clause_at_sorted|].
  apply Forall_map; eapply Forall_impl; [|exact H]; intros c HC; apply quote_clause_typed,HC. Qed.

(** Forward beta infrastructure.  Input environments are only assembler
    bookkeeping, not fields of any object-language relation. *)
Inductive Inputs {n} : list(nat*named) -> NT.environment n -> list(Term nat n) -> NT.environment n -> Prop :=
| inputs_nil e : Inputs [] e [] e
| inputs_cons x A fields e u args final : Inputs fields (NT.update e x u) args final ->
    Inputs ((x,A)::fields) e (u::args) final.
Lemma named_application_reduce {n} (e:NT.environment n) x A body f u result :
  NT.evaluate (NLam x A body) e = Some f ->
  NT.evaluate body (NT.update e x u) = Some result ->
  reduces_to nat n (app f u) result.
Proof.
  cbn [NT.evaluate]; destruct (NT.evaluate A e) as [a|] eqn:HA;
    destruct (NT.evaluate body (NT.extend x e)) as [b|] eqn:HB; try discriminate.
  intros HF HR; injection HF as <-.
  rewrite NB.evaluate_substitution,HB in HR; cbn [option_map] in HR; injection HR as <-.
  apply rtc_in,step_beta.
Qed.
Lemma spine_reduces {n} (f g:Term nat n) xs : reduces_to nat n f g ->
  reduces_to nat n (NB.apply_spine f xs) (NB.apply_spine g xs).
Proof. revert f g; induction xs; intros f g H; cbn [NB.apply_spine]; [exact H|].
  apply IHxs,(@app_cong_l nat (reduces_to nat) _),H. Qed.
Lemma named_spine_reduce {n} fields (e:NT.environment n) args final : Inputs fields e args final ->
  forall body f result, NT.evaluate (nlams fields body) e = Some f ->
  NT.evaluate body final = Some result -> reduces_to nat n (NB.apply_spine f args) result.
Proof.
  intro HI; induction HI as [e|x domain fields e u args final HI IH]; intros body f result HF HR.
  - cbn [nlams fold_right] in HF; rewrite HF in HR; injection HR as <-; reflexivity.
  - change (NT.evaluate (NLam x domain (nlams fields body)) e = Some f) in HF.
    destruct (NB.named_application_result e x domain (nlams fields body) f u HF) as [f1 [E1 _]].
    cbn [NB.apply_spine]; eapply rtc_trans.
    + apply spine_reduces; eapply named_application_reduce; eassumption.
    + eapply IH; eassumption.
Qed.
Lemma closed_spine_reduce {n} fields body ok args final result :
  Inputs fields (fun _=>None) args final -> NT.evaluate body final = Some result ->
  reduces_to nat n (NB.apply_spine (lift_closed (close (nlams fields body) ok)) args) result.
Proof. intros HI HR; eapply named_spine_reduce; [exact HI|apply NT.evaluate_close|exact HR]. Qed.

Theorem list_nil_beta {n} r (E R s z:Term nat n) :
  reduces_to nat n (NB.apply_spine (nil_at r E) [R;s;z]) z.
Proof.
  change (reduces_to nat n (NB.apply_spine (lift_closed (nil r)) [E;R;s;z]) z).
  unfold nil; eapply closed_spine_reduce; [repeat constructor|reflexivity].
Qed.
Theorem list_cons_beta {n} r (E x L R s z:Term nat n) :
  reduces_to nat n (NB.apply_spine (cons_at r E x L) [R;s;z])
    (app (app s x) (NB.apply_spine L [R;s;z])).
Proof.
  change (reduces_to nat n (NB.apply_spine (lift_closed (cons r)) [E;x;L;R;s;z])
    (app (app s x) (NB.apply_spine L [R;s;z]))).
  unfold cons; eapply closed_spine_reduce; [repeat constructor|reflexivity].
Qed.
Theorem clause0_beta {n} (h R f0 f1 f2:Term nat n) :
  reduces_to nat n (NB.apply_spine (fact h) [R;f0;f1;f2]) (app f0 h).
Proof.
  change (reduces_to nat n (NB.apply_spine (lift_closed clause0) [h;R;f0;f1;f2]) (app f0 h)).
  unfold clause0; eapply closed_spine_reduce; [repeat constructor|reflexivity].
Qed.
Theorem clause1_beta {n} (p h R f0 f1 f2:Term nat n) :
  reduces_to nat n (NB.apply_spine (unary p h) [R;f0;f1;f2]) (app (app f1 p) h).
Proof.
  change (reduces_to nat n (NB.apply_spine (lift_closed clause1) [p;h;R;f0;f1;f2]) (app (app f1 p) h)).
  unfold clause1; eapply closed_spine_reduce; [repeat constructor|reflexivity].
Qed.
Theorem clause2_beta {n} (p q h R f0 f1 f2:Term nat n) :
  reduces_to nat n (NB.apply_spine (binary p q h) [R;f0;f1;f2]) (app (app (app f2 p) q) h).
Proof.
  change (reduces_to nat n (NB.apply_spine (lift_closed clause2) [p;q;h;R;f0;f1;f2])
    (app (app (app f2 p) q) h)).
  unfold clause2; eapply closed_spine_reduce; [repeat constructor|reflexivity].
Qed.

(** Open assembly requires a successful-run proof, just like [close]; there
    is no fallback term for a malformed or unresolved template. *)
Definition open_term {n} t (e:NT.environment n)
  (ok:match NT.evaluate t e with Some _=>true | None=>false end=true) : Term nat n.
Proof. destruct (NT.evaluate t e) as [u|]; [exact u|discriminate ok]. Defined.
Lemma open_term_evaluates {n} t (e:NT.environment n) ok :
  NT.evaluate t e = Some (open_term t e ok).
Proof. unfold open_term; destruct (NT.evaluate t e); [reflexivity|discriminate ok]. Qed.
Definition step_env {n} (R s:Term nat n) := NT.update (NT.update (fun _=>None) 10 R) 11 s.
Definition step_at {n} (R s:Term nat n) := open_term support_step (step_env R s) eq_refl.
Definition scan {n} (cs R s z:Term nat n) := NB.apply_spine cs [R;step_at R s;z].
Definition prepend {n} (s:Term nat n) xs (z:Term nat n) :=
  fold_right (fun a tail=>app(app s a)tail) z xs.
Theorem support_dispatch_beta {n} (cs R s z:Term nat n) :
  reduces_to nat n (NB.apply_spine (support_at cs) [R;s;z]) (scan cs R s z).
Proof.
  change (reduces_to nat n (NB.apply_spine (lift_closed support) [cs;R;s;z]) (scan cs R s z)).
  unfold support; eapply closed_spine_reduce; [repeat constructor|reflexivity].
Qed.
Theorem step_fact_beta {n} (h R s z:Term nat n) :
  reduces_to nat n (app (app (step_at R s) (fact h)) z) (app(app s h)z).
Proof.
  unfold step_at; eapply rtc_trans.
  - eapply named_spine_reduce with (fields:=[(20,C);(21,NVar 10)]) (e:=step_env R s) (args:=[fact h;z]).
    + repeat constructor.
    + apply open_term_evaluates.
    + reflexivity.
  - eapply rtc_trans; [apply clause0_beta|].
    eapply named_application_reduce with (e:=NT.update (NT.update (fun _=>None) 11 s) 21 z)
      (x:=30) (A:=A) (body:=napps (NVar 11) [NVar 30;NVar 21]); reflexivity.
Qed.
Theorem step_unary_beta {n} (p h R s z:Term nat n) :
  reduces_to nat n (app (app (step_at R s) (unary p h)) z) (app(app s h)(app(app s p)z)).
Proof.
  unfold step_at; eapply rtc_trans.
  - eapply named_spine_reduce with (fields:=[(20,C);(21,NVar 10)]) (e:=step_env R s) (args:=[unary p h;z]).
    + repeat constructor.
    + apply open_term_evaluates.
    + reflexivity.
  - eapply rtc_trans; [apply clause1_beta|].
    eapply named_spine_reduce with (fields:=[(30,A);(31,A)]) (args:=[p;h])
      (e:=NT.update (NT.update (fun _=>None) 11 s) 21 z)
      (body:=napps (NVar 11) [NVar 31;napps (NVar 11) [NVar 30;NVar 21]]).
    + repeat constructor.
    + reflexivity.
    + reflexivity.
Qed.
Theorem step_binary_beta {n} (p q h R s z:Term nat n) :
  reduces_to nat n (app (app (step_at R s) (binary p q h)) z)
    (app(app s h)(app(app s p)(app(app s q)z))).
Proof.
  unfold step_at; eapply rtc_trans.
  - eapply named_spine_reduce with (fields:=[(20,C);(21,NVar 10)]) (e:=step_env R s) (args:=[binary p q h;z]).
    + repeat constructor.
    + apply open_term_evaluates.
    + reflexivity.
  - eapply rtc_trans; [apply clause2_beta|].
    eapply named_spine_reduce with (fields:=[(30,A);(31,A);(32,A)]) (args:=[p;q;h])
      (e:=NT.update (NT.update (fun _=>None) 11 s) 21 z)
      (body:=napps (NVar 11) [NVar 32;napps (NVar 11) [NVar 30;napps (NVar 11) [NVar 31;NVar 21]]]).
    + repeat constructor.
    + reflexivity.
    + reflexivity.
Qed.
Theorem quote_clause_step_beta {n} (c:Clause(Term nat n)) R s z :
  reduces_to nat n (app(app(step_at R s)(quote_clause c))z) (prepend s (atoms c) z).
Proof. destruct c; [apply step_fact_beta|apply step_unary_beta|apply step_binary_beta]. Qed.
Theorem list_quote_beta {n} r (E:Term nat n) xs R s z :
  reduces_to nat n (NB.apply_spine (quote_list r E xs) [R;s;z]) (prepend s xs z).
Proof.
  induction xs; cbn [quote_list prepend fold_right]; [apply list_nil_beta|].
  eapply rtc_trans; [apply list_cons_beta|apply (@app_cong_r nat (reduces_to nat) _),IHxs].
Qed.
Lemma prepend_append {n} (s:Term nat n) xs ys z :
  prepend s (xs++ys) z = prepend s xs (prepend s ys z).
Proof. unfold prepend; apply fold_right_app. Qed.
Theorem scan_quote_beta {n} (cs:list(Clause(Term nat n))) R s z :
  reduces_to nat n (scan (quote_clauses cs) R s z) (prepend s (support_of cs) z).
Proof.
  induction cs as [|c cs IH]; cbn [quote_clauses map quote_list support_of flat_map];
    unfold scan at 1.
  - apply list_nil_beta.
  - eapply rtc_trans; [apply list_cons_beta|].
    eapply rtc_trans; [apply (@app_cong_r nat (reduces_to nat) _),IH|].
    rewrite prepend_append; apply quote_clause_step_beta.
Qed.
Theorem support_dispatch_quote_beta {n} (cs:list(Clause(Term nat n))) R s z :
  reduces_to nat n (NB.apply_spine (support_at(quote_clauses cs)) [R;s;z])
    (prepend s (support_of cs) z).
Proof. eapply rtc_trans; [apply support_dispatch_beta|apply scan_quote_beta]. Qed.

(** Full list computation uses a common explicit lambda reduct.  Equality
    of applications alone is not promoted to function eta or parametricity. *)
Definition map_clause {X Y} (f:X->Y) (c:Clause X) : Clause Y :=
  match c with Fact h=>Fact(f h) | Unary p h=>Unary(f p)(f h)
  | Binary p q h=>Binary(f p)(f q)(f h) end.
Lemma atoms_map {X Y} (f:X->Y) c : atoms(map_clause f c)=map f(atoms c).
Proof. destruct c; reflexivity. Qed.
Lemma support_of_map {X Y} (f:X->Y) cs : support_of(map(map_clause f)cs)=map f(support_of cs).
Proof. induction cs; cbn [support_of map flat_map]; [reflexivity|].
  rewrite atoms_map,map_app; unfold support_of in IHcs; now rewrite IHcs. Qed.
Lemma quote_clause_rename m n (rho:Fin m->Fin n) c :
  rename rho (quote_clause c)=quote_clause(map_clause (rename rho) c).
Proof. destruct c; unfold quote_clause,fact,unary,binary; cbn [rename map_clause]; now rewrite rename_lift_closed. Qed.
Lemma list_at_rename r m n (rho:Fin m->Fin n) E :
  rename rho(list_at r E)=list_at r(rename rho E).
Proof. unfold list_at; cbn [rename]; now rewrite rename_lift_closed. Qed.
Lemma quote_list_rename r m n (rho:Fin m->Fin n) E xs :
  rename rho(quote_list r E xs)=quote_list r(rename rho E)(map(rename rho)xs).
Proof. induction xs; cbn [quote_list map]; unfold nil_at,cons_at; cbn [rename];
  rewrite rename_lift_closed; [reflexivity|now rewrite IHxs]. Qed.
Lemma quote_clauses_rename m n (rho:Fin m->Fin n) cs :
  rename rho(quote_clauses cs)=quote_clauses(map(map_clause(rename rho))cs).
Proof.
  unfold quote_clauses; rewrite quote_list_rename; unfold clause_at; rewrite rename_lift_closed.
  rewrite !map_map; f_equal; apply map_ext; intro c; apply quote_clause_rename.
Qed.
Definition lift3 {n} (t:Term nat n) := shift(shift(shift t)).
Definition list_expansion {n} (E:Term nat n) xs : Term nat n :=
  lam (𝓤 0) (lam (Arrow (shift E) (Arrow (var fzero) (var fzero)))
    (lam (var(fsucc fzero))
      (prepend (var(fsucc fzero)) (map lift3 xs) (var fzero)))).
Lemma lift3_quote_list {n} r (E:Term nat n) xs :
  lift3(quote_list r E xs)=quote_list r(lift3 E)(map lift3 xs).
Proof. unfold lift3,shift; rewrite !quote_list_rename,!map_map; reflexivity. Qed.
Lemma lift3_raw {n} : lift3(@raw n)=@raw(S(S(S n))).
Proof. unfold lift3,raw; rewrite <- !lift_closed_shift; reflexivity. Qed.
Lemma lift3_clause {n} : lift3(@clause_at n)=@clause_at(S(S(S n))).
Proof. unfold lift3,clause_at; rewrite <- !lift_closed_shift; reflexivity. Qed.
Lemma lift3_quote_clauses {n} (cs:list(Clause(Term nat n))) :
  lift3(quote_clauses cs)=quote_clauses(map(map_clause lift3)cs).
Proof.
  unfold lift3,shift; rewrite !quote_clauses_rename,!map_map.
  f_equal; apply map_ext; intro c; destruct c; reflexivity.
Qed.
Theorem quote_list_expansion_beta {n} r (E:Term nat n) xs :
  reduces_to nat n (quote_list r E xs) (list_expansion E xs).
Proof.
  destruct xs as [|x xs]; cbn [quote_list].
  - change (reduces_to nat n (NB.apply_spine(lift_closed(nil r))[E]) (list_expansion E [])).
    unfold nil; eapply closed_spine_reduce with (fields:=[(0,NSort r)]);
      [repeat constructor|reflexivity].
  - change (reduces_to nat n (NB.apply_spine(lift_closed(cons r))[E;x;quote_list r E xs])
      (list_expansion E (x::xs))).
    unfold cons; eapply rtc_trans.
    + eapply closed_spine_reduce with (fields:=[(0,NSort r);(2,NVar 0);(1,List r (NVar 0))]);
        [repeat constructor|reflexivity].
    + unfold list_expansion; apply (@λ_cong_r nat (reduces_to nat) _),
        (@λ_cong_r nat (reduces_to nat) _),(@λ_cong_r nat (reduces_to nat) _).
      change (reduces_to nat (S(S(S n)))
        (app(app(var(fsucc fzero))(lift3 x))
          (NB.apply_spine(lift3(quote_list r E xs))[var(fsucc(fsucc fzero));var(fsucc fzero);var fzero]))
        (app(app(var(fsucc fzero))(lift3 x)) (prepend (var(fsucc fzero))(map lift3 xs)(var fzero)))).
      apply (@app_cong_r nat (reduces_to nat) _); rewrite lift3_quote_list; apply list_quote_beta.
Qed.
Theorem support_quote_expansion_beta {n} (cs:list(Clause(Term nat n))) :
  reduces_to nat n (support_at(quote_clauses cs)) (list_expansion raw (support_of cs)).
Proof.
  change (reduces_to nat n (NB.apply_spine(lift_closed support)[quote_clauses cs])
    (list_expansion raw (support_of cs))).
  unfold support; eapply rtc_trans.
  - eapply closed_spine_reduce with (fields:=[(0,NClosed clause_list)]);
      [repeat constructor|reflexivity].
  - unfold list_expansion; apply (@λ_cong_r nat (reduces_to nat) _),
      (@λ_cong_r nat (reduces_to nat) _),(@λ_cong_r nat (reduces_to nat) _).
    change (reduces_to nat (S(S(S n)))
      (scan (lift3(quote_clauses cs)) (var(fsucc(fsucc fzero))) (var(fsucc fzero)) (var fzero))
      (prepend (var(fsucc fzero))(map lift3(support_of cs))(var fzero))).
    rewrite lift3_quote_clauses,<-support_of_map; apply scan_quote_beta.
Qed.
Theorem support_quote_equiv {n} (cs:list(Clause(Term nat n))) :
  support_at(quote_clauses cs) =ᵝ quote_list 2 raw (support_of cs).
Proof.
  apply def_equiv_prop; exists (list_expansion raw (support_of cs)); split;
    [apply support_quote_expansion_beta|apply quote_list_expansion_beta].
Qed.

End RepresentedCheckerClauses.
