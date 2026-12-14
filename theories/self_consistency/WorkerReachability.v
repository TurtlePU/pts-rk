(** Subject, argument and selected-declaration reachability for the literal
    producer workers. The paired substitution invariant uses original contexts. *)
From Stdlib Require Import Lists.List Bool.Bool.
From PTSrk Require Import Syntax Context.
From PTSrk.SelfConsistency Require Import NativeProofCodes PositiveNormalizationCertificates
  NormalizationReadbackScripts ScopedTermZipper ScopedQueryMoves ScopedQueryExecution
  SubstitutionQueryPaths.
Module WorkerReachability.
Import NativeProofCodes.NativeProofCodes PositiveNormalizationCertificates.PositiveNormalizationCertificates
  NormalizationReadbackScripts.NormalizationReadbackScripts ScopedTermZipper.ScopedTermZipper
  ScopedQueryMoves.ScopedQueryMoves ScopedQueryExecution.ScopedQueryExecution
  SubstitutionQueryPaths.SubstitutionQueryPaths.
Section Source.
Context {k : nat} (base : Ctx nat k) (source : Term nat k).
Definition reached (x : configuration k) := exists actions ps,
  fst (execute actions (Focus Top source))=Some (x,ps).
Definition located {n} (G : Ctx nat n) (t : Term nat n) :=
  exists z : zipper n k,reached (Focus z t) /\ scope z base=G.
Lemma reached_append actions x y ps : reached x ->
  fst (execute actions x)=Some (y,ps) -> reached y.
Proof.
  intros [before [qs E]] F;exists (List.app before actions),(List.app qs ps).
  eapply execute_append;eassumption.
Qed.
Lemma source_located : located base source.
Proof. exists Top;split;[exists Datatypes.nil,Datatypes.nil|];reflexivity. Qed.
Lemma located_expand n (G : Ctx nat n) t u w : located G t -> witness_target t w=Some u -> located G u.
Proof.
  intros [z [HR EG]] ET;destruct (expand_available _ _ z t u w ET) as [p EP].
  exists z;split;[|exact EG].
  eapply reached_append with (actions:=Datatypes.cons (Expand w) Datatypes.nil)
    (ps:=Datatypes.cons p Datatypes.nil);[exact HR|].
  cbn [execute fst];rewrite EP;reflexivity.
Qed.
Lemma product_parts n (G : Ctx nat n) A B : located G (Π A B) -> located G A /\ located (G & A) B.
Proof.
  intros [z [HR <-]];split;[exists (ZPiLeft z B)|exists (ZPiRight z A)];split;try reflexivity.
  - eapply reached_append with (actions:=Datatypes.cons (Down false) Datatypes.nil) (ps:=Datatypes.nil);[exact HR|reflexivity].
  - eapply reached_append with (actions:=Datatypes.cons (Down true) Datatypes.nil) (ps:=Datatypes.nil);[exact HR|reflexivity].
Qed.
Lemma lambda_parts n (G : Ctx nat n) A b : located G (lam A b) -> located G A /\ located (G & A) b.
Proof.
  intros [z [HR <-]];split;[exists (ZLamLeft z b)|exists (ZLamRight z A)];split;try reflexivity.
  - eapply reached_append with (actions:=Datatypes.cons (Down false) Datatypes.nil) (ps:=Datatypes.nil);[exact HR|reflexivity].
  - eapply reached_append with (actions:=Datatypes.cons (Down true) Datatypes.nil) (ps:=Datatypes.nil);[exact HR|reflexivity].
Qed.
Lemma application_parts n (G : Ctx nat n) f u : located G (app f u) -> located G f /\ located G u.
Proof.
  intros [z [HR <-]];split;[exists (ZAppLeft z u)|exists (ZAppRight z f)];split;try reflexivity.
  - eapply reached_append with (actions:=Datatypes.cons (Down false) Datatypes.nil) (ps:=Datatypes.nil);[exact HR|reflexivity].
  - eapply reached_append with (actions:=Datatypes.cons (Down true) Datatypes.nil) (ps:=Datatypes.nil);[exact HR|reflexivity].
Qed.
Definition cut_located m n (G : Ctx nat (S m+n)) t u :=
  located G t /\ located (G ◁ⁱ u) (t ◁ᵢ u) /\
  located (@shrink nat (S m) n G) u /\ located (@shrink nat (S m) n G) (@squeeze nat m n G).
Lemma beta_cut n (G : Ctx nat n) Ann body u : located G (app (lam Ann body) u) ->
  cut_located 0 n (G & Ann) body u.
Proof.
  intro HR;destruct (application_parts _ _ _ _ HR) as [HF HU].
  destruct (lambda_parts _ _ _ _ HF) as [HA HB].
  split;[exact HB|split;[|split;assumption]].
  eapply located_expand with (w:=WBeta (NAtomic ASort) (NAtomic ASort));[exact HR|reflexivity].
Qed.
Lemma cut_expand m n (G : Ctx nat (S m+n)) t v u w :
  cut_located m n G t u -> witness_target t w=Some v -> cut_located m n G v u.
Proof.
  intros [HT [HS [HU HA]]] ET;split;[eapply located_expand;eassumption|split;[|split;assumption]].
  eapply located_expand;[exact HS|];unfold subst_at;apply witness_target_replace,ET.
Qed.
Lemma cut_product m n (G : Ctx nat (S m+n)) A B u : cut_located m n G (Π A B) u ->
  cut_located m n G A u /\ cut_located (S m) n (G & A) B u.
Proof.
  intros [HT [HS [HU HA]]];destruct (product_parts _ _ _ _ HT) as [TA TB].
  destruct (product_parts _ _ _ _ HS) as [SA SB].
  split;split;try assumption;split;try assumption;split;assumption.
Qed.
Lemma cut_lambda m n (G : Ctx nat (S m+n)) A b u : cut_located m n G (lam A b) u ->
  cut_located m n G A u /\ cut_located (S m) n (G & A) b u.
Proof.
  intros [HT [HS [HU HA]]];destruct (lambda_parts _ _ _ _ HT) as [TA TB].
  destruct (lambda_parts _ _ _ _ HS) as [SA SB].
  split;split;try assumption;split;try assumption;split;assumption.
Qed.
Lemma cut_application m n (G : Ctx nat (S m+n)) f x u : cut_located m n G (app f x) u ->
  cut_located m n G f u /\ cut_located m n G x u.
Proof.
  intros [HT [HS [HU HA]]];destruct (application_parts _ _ _ _ HT) as [TF TX].
  destruct (application_parts _ _ _ _ HS) as [SF SX].
  split;split;try assumption;split;try assumption;split;assumption.
Qed.
End Source.
End WorkerReachability.
Print Assumptions WorkerReachability.beta_cut.
Print Assumptions WorkerReachability.cut_expand.
Print Assumptions WorkerReachability.cut_product.
Print Assumptions WorkerReachability.cut_lambda.
Print Assumptions WorkerReachability.cut_application.
