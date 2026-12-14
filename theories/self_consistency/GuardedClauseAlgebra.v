(** Positive Horn proofs over the concrete represented clause dictionary.
    Each constructor retains membership of its ACTUAL clause.  Endpoint
    membership alone is never admission.  Models and interpretation handlers
    are separate consumer arguments, not fields of the proof relation. *)
From Stdlib Require Import Lists.List Arith.PeanoNat.
From PTSrk Require Import -(notations) Syntax.
From PTSrk Require Import Context Typing Ranks Reduction AbstractRewriting Congruence DefEq.
From Interpretation_of_R Require Import DirectRCommonCodes DirectRKernel DirectRCheck DirectRStructural.
From PTSrk.SelfConsistency Require Import InternalCarrier RepresentedCheckerClauses
  ClauseDictionaryInterface NamedTemplates NamedBeta.
Import ListNotations.

Module GuardedClauseAlgebra.
Import CommonCodes Core Structural.
Module IC := InternalCarrier.InternalCarrier.
Module RC := RepresentedCheckerClauses.RepresentedCheckerClauses.
Module CD := ClauseDictionaryInterface.ClauseDictionaryInterface.
Module NT := NamedTemplates.NamedTemplates.
Module NB := NamedBeta.NamedBeta.

Definition A := NClosed IC.carrier.
Definition C := NClosed RC.clause.
Definition L := NClosed RC.clause_list.
Definition Clause0 h := NApp (NClosed RC.clause0) h.
Definition Clause1 p h := napps (NClosed RC.clause1) [p;h].
Definition Clause2 p q h := napps (NClosed RC.clause2) [p;q;h].
Definition Guard cs c := CD.Guard C cs c.
Definition Assignment := nArrow A (NSort 1).
Definition Fact X cs := npis [(30,A);(31,Guard cs (Clause0 (NVar 30)))]
  (NApp X (NVar 30)).
Definition Unary X cs := npis [(30,A);(31,A);(32,Guard cs (Clause1 (NVar 30) (NVar 31)));
  (33,NApp X (NVar 30))] (NApp X (NVar 31)).
Definition Binary X cs := npis [(30,A);(31,A);(32,A);
  (33,Guard cs (Clause2 (NVar 30) (NVar 31) (NVar 32)));
  (34,NApp X (NVar 30));(35,NApp X (NVar 31))] (NApp X (NVar 32)).
Definition proof_fields cs := [(10,Assignment);(11,Fact (NVar 10) cs);
  (12,Unary (NVar 10) cs);(13,Binary (NVar 10) cs)].
Definition ProofBody cs h := npis (proof_fields cs) (NApp (NVar 10) h).
Definition family_fields := [(0,L);(1,A)].
Definition family_type := close (npis family_fields (NSort 8)) eq_refl.
Definition family := close (nlams family_fields (ProofBody (NVar 0) (NVar 1))) eq_refl.
Definition Proof cs h := napps (NClosed family) [cs;h].
Definition fact_family := close (nlams [(0,L);(10,Assignment)] (Fact (NVar 10) (NVar 0))) eq_refl.
Definition unary_family := close (nlams [(0,L);(10,Assignment)] (Unary (NVar 10) (NVar 0))) eq_refl.
Definition binary_family := close (nlams [(0,L);(10,Assignment)] (Binary (NVar 10) (NVar 0))) eq_refl.
Definition handler_type := close (npis [(0,L);(10,Assignment)] (NSort 7)) eq_refl.
Theorem fact_sorted : Typed ε fact_family handler_type.
Proof. RkCheck.certify_with 2048. Qed.
Theorem unary_sorted : Typed ε unary_family handler_type.
Proof. RkCheck.certify_with 2048. Qed.
Theorem binary_sorted : Typed ε binary_family handler_type.
Proof. RkCheck.certify_with 2048. Qed.
Theorem family_type_sorted : Typed ε family_type (𝓤 7).
Proof. RkCheck.certify_with 2048. Qed.
Theorem family_sorted : Typed ε family family_type.
Proof. RkCheck.certify_with 2048. Qed.

Definition node0_fields := [(0,L);(1,A);(20,Guard (NVar 0) (Clause0 (NVar 1)))].
Definition node1_fields := [(0,L);(2,A);(1,A);
  (20,Guard (NVar 0) (Clause1 (NVar 2) (NVar 1)));(21,Proof (NVar 0) (NVar 2))].
Definition node2_fields := [(0,L);(2,A);(3,A);(1,A);
  (20,Guard (NVar 0) (Clause2 (NVar 2) (NVar 3) (NVar 1)));
  (21,Proof (NVar 0) (NVar 2));(22,Proof (NVar 0) (NVar 3))].
Definition node0_body := napps (NVar 11) [NVar 1;NVar 20].
Definition children p := napps p [NVar 10;NVar 11;NVar 12;NVar 13].
Definition node1_body := napps (NVar 12) [NVar 2;NVar 1;NVar 20;children (NVar 21)].
Definition node2_body := napps (NVar 13)
  [NVar 2;NVar 3;NVar 1;NVar 20;children (NVar 21);children (NVar 22)].
Definition node0_type := close (npis node0_fields (Proof (NVar 0) (NVar 1))) eq_refl.
Definition node1_type := close (npis node1_fields (Proof (NVar 0) (NVar 1))) eq_refl.
Definition node2_type := close (npis node2_fields (Proof (NVar 0) (NVar 1))) eq_refl.
Definition node0 := close (nlams (node0_fields++proof_fields (NVar 0)) node0_body) eq_refl.
Definition node1 := close (nlams (node1_fields++proof_fields (NVar 0)) node1_body) eq_refl.
Definition node2 := close (nlams (node2_fields++proof_fields (NVar 0)) node2_body) eq_refl.
Theorem node0_type_sorted : Typed ε node0_type (𝓤 8).
Proof. RkCheck.certify_with 4096. Qed.
Theorem node1_type_sorted : Typed ε node1_type (𝓤 9).
Proof. RkCheck.certify_with 4096. Qed.
Theorem node2_type_sorted : Typed ε node2_type (𝓤 9).
Proof. RkCheck.certify_with 4096. Qed.
Theorem node0_typed : Typed ε node0 node0_type.
Proof. RkCheck.certify_with 4096. Qed.
Theorem node1_typed : Typed ε node1 node1_type.
Proof. RkCheck.certify_with 4096. Qed.
Theorem node2_typed : Typed ε node2 node2_type.
Proof. RkCheck.certify_with 4096. Qed.

Definition consume_fields := [(0,L);(1,A);(10,Assignment);(11,Fact (NVar 10) (NVar 0));
  (12,Unary (NVar 10) (NVar 0));(13,Binary (NVar 10) (NVar 0));
  (21,Proof (NVar 0) (NVar 1))].
Definition consume_type := close (npis consume_fields (NApp (NVar 10) (NVar 1))) eq_refl.
Definition consume_body := children (NVar 21).
Definition consume := close (nlams consume_fields consume_body) eq_refl.
Theorem consume_type_sorted : Typed ε consume_type (𝓤 9).
Proof. RkCheck.certify_with 4096. Qed.
Theorem consume_typed : Typed ε consume consume_type.
Proof. RkCheck.certify_with 4096. Qed.

(** Direct interfaces in arbitrary original contexts. *)
Definition proof_at {n} (cs h : Term nat n) := NB.apply_spine (lift_closed family) [cs;h].
Definition node0_at {n} (cs h g : Term nat n) := NB.apply_spine (lift_closed node0) [cs;h;g].
Definition node1_at {n} (cs p h g pp : Term nat n) := NB.apply_spine (lift_closed node1) [cs;p;h;g;pp].
Definition node2_at {n} (cs p q h g pp pq : Term nat n) := NB.apply_spine (lift_closed node2) [cs;p;q;h;g;pp;pq].
Definition handler_env {n} (cs X : Term nat n) := NT.update (NT.update (fun _=>None) 0 cs) 10 X.
Definition fact_at {n} (cs X : Term nat n) := RC.open_term (Fact (NVar 10) (NVar 0)) (handler_env cs X) eq_refl.
Definition unary_at {n} (cs X : Term nat n) := RC.open_term (Unary (NVar 10) (NVar 0)) (handler_env cs X) eq_refl.
Definition binary_at {n} (cs X : Term nat n) := RC.open_term (Binary (NVar 10) (NVar 0)) (handler_env cs X) eq_refl.
Definition consume_at {n} (cs h X f u b p : Term nat n) :=
  NB.apply_spine (lift_closed consume) [cs;h;X;f;u;b;p].

Theorem proof_at_sorted {n} (G : Ctx nat n) cs h :
  Typed G cs (RC.list_at 4 RC.clause_at) -> Typed G h RC.raw ->
  Typed G (proof_at cs h) (𝓤 8).
Proof.
  intros Hcs Hh; unfold proof_at.
  eapply NB.named_spine_application with (fields:=family_fields) (e:=fun _=>None) (body:=NSort 8).
  - eapply NB.named_spine_cons; [reflexivity|exact Hcs|].
    eapply NB.named_spine_cons; [reflexivity|exact Hh|constructor].
  - exact (NT.evaluate_close (npis family_fields (NSort 8)) eq_refl n (fun _=>None)).
  - reflexivity.
  - apply lift_closed_typed,family_sorted.
Qed.
Theorem node0_at_typed {n} (G : Ctx nat n) cs h g :
  Typed G cs (RC.list_at 4 RC.clause_at) -> Typed G h RC.raw ->
  Typed G g (CD.guard_at RC.clause_at cs (RC.fact h)) ->
  Typed G (node0_at cs h g) (proof_at cs h).
Proof.
  intros Hcs Hh Hg; unfold node0_at.
  eapply NB.named_spine_application with (fields:=node0_fields) (e:=fun _=>None)
    (body:=Proof (NVar 0) (NVar 1)).
  - eapply NB.named_spine_cons; [reflexivity|exact Hcs|].
    eapply NB.named_spine_cons; [reflexivity|exact Hh|].
    eapply NB.named_spine_cons; [reflexivity|exact Hg|constructor].
  - exact (NT.evaluate_close (npis node0_fields (Proof (NVar 0) (NVar 1))) eq_refl n (fun _=>None)).
  - reflexivity.
  - apply lift_closed_typed,node0_typed.
Qed.
Theorem node1_at_typed {n} (G : Ctx nat n) cs p h g pp :
  Typed G cs (RC.list_at 4 RC.clause_at) -> Typed G p RC.raw -> Typed G h RC.raw ->
  Typed G g (CD.guard_at RC.clause_at cs (RC.unary p h)) ->
  Typed G pp (proof_at cs p) -> Typed G (node1_at cs p h g pp) (proof_at cs h).
Proof.
  intros Hcs Hp Hh Hg Hpp; unfold node1_at.
  eapply NB.named_spine_application with (fields:=node1_fields) (e:=fun _=>None)
    (body:=Proof (NVar 0) (NVar 1)).
  - eapply NB.named_spine_cons; [reflexivity|exact Hcs|].
    eapply NB.named_spine_cons; [reflexivity|exact Hp|].
    eapply NB.named_spine_cons; [reflexivity|exact Hh|].
    eapply NB.named_spine_cons; [reflexivity|exact Hg|].
    eapply NB.named_spine_cons; [reflexivity|exact Hpp|constructor].
  - exact (NT.evaluate_close (npis node1_fields (Proof (NVar 0) (NVar 1))) eq_refl n (fun _=>None)).
  - reflexivity.
  - apply lift_closed_typed,node1_typed.
Qed.
Theorem node2_at_typed {n} (G : Ctx nat n) cs p q h g pp pq :
  Typed G cs (RC.list_at 4 RC.clause_at) -> Typed G p RC.raw -> Typed G q RC.raw -> Typed G h RC.raw ->
  Typed G g (CD.guard_at RC.clause_at cs (RC.binary p q h)) ->
  Typed G pp (proof_at cs p) -> Typed G pq (proof_at cs q) ->
  Typed G (node2_at cs p q h g pp pq) (proof_at cs h).
Proof.
  intros Hcs Hp Hq Hh Hg Hpp Hpq; unfold node2_at.
  eapply NB.named_spine_application with (fields:=node2_fields) (e:=fun _=>None)
    (body:=Proof (NVar 0) (NVar 1)).
  - eapply NB.named_spine_cons; [reflexivity|exact Hcs|].
    eapply NB.named_spine_cons; [reflexivity|exact Hp|].
    eapply NB.named_spine_cons; [reflexivity|exact Hq|].
    eapply NB.named_spine_cons; [reflexivity|exact Hh|].
    eapply NB.named_spine_cons; [reflexivity|exact Hg|].
    eapply NB.named_spine_cons; [reflexivity|exact Hpp|].
    eapply NB.named_spine_cons; [reflexivity|exact Hpq|constructor].
  - exact (NT.evaluate_close (npis node2_fields (Proof (NVar 0) (NVar 1))) eq_refl n (fun _=>None)).
  - reflexivity.
  - apply lift_closed_typed,node2_typed.
Qed.
Theorem consume_at_typed {n} (G : Ctx nat n) cs h X f u b p :
  Typed G cs (RC.list_at 4 RC.clause_at) -> Typed G h RC.raw ->
  Typed G X (Arrow RC.raw (𝓤 1)) ->
  Typed G f (fact_at cs X) -> Typed G u (unary_at cs X) -> Typed G b (binary_at cs X) ->
  Typed G p (proof_at cs h) -> Typed G (consume_at cs h X f u b p) (app X h).
Proof.
  intros Hcs Hh HX Hf Hu Hb Hp; unfold consume_at.
  eapply NB.named_spine_application with (fields:=consume_fields) (e:=fun _=>None)
    (body:=NApp (NVar 10) (NVar 1)).
  - eapply NB.named_spine_cons; [reflexivity|exact Hcs|].
    eapply NB.named_spine_cons; [reflexivity|exact Hh|].
    eapply NB.named_spine_cons; [reflexivity|exact HX|].
    eapply NB.named_spine_cons; [reflexivity|exact Hf|].
    eapply NB.named_spine_cons; [reflexivity|exact Hu|].
    eapply NB.named_spine_cons; [reflexivity|exact Hb|].
    eapply NB.named_spine_cons; [reflexivity|exact Hp|constructor].
  - exact (NT.evaluate_close (npis consume_fields (NApp (NVar 10) (NVar 1))) eq_refl n (fun _=>None)).
  - reflexivity.
  - apply lift_closed_typed,consume_typed.
Qed.

(** Uniform rank-two rule interpretation of an arbitrary clause.  The
    inhabited rank-one domain equalizes the fact case's rank. *)
Definition one := close (NPi 50 (NSort 0) (nArrow (NVar 50) (NVar 50))) eq_refl.
Definition unit := close (nlams [(50,NSort 0);(51,NVar 50)] (NVar 51)) eq_refl.
Theorem one_sorted : Typed ε one (𝓤 1).
Proof. RkCheck.certify_with 128. Qed.
Theorem unit_typed : Typed ε unit one.
Proof. RkCheck.certify_with 128. Qed.
Definition rule0 X := NLam 30 A (nArrow (NClosed one) (NApp X (NVar 30))).
Definition rule1 X := nlams [(30,A);(31,A)] (nArrow (NApp X (NVar 30)) (NApp X (NVar 31))).
Definition rule2 X := nlams [(30,A);(31,A);(32,A)]
  (nArrow (NApp X (NVar 30)) (nArrow (NApp X (NVar 31)) (NApp X (NVar 32)))).
Definition rule_fields := [(10,Assignment);(2,C)].
Definition rule_body := napps (NVar 2) [NSort 2;rule0 (NVar 10);rule1 (NVar 10);rule2 (NVar 10)].
Definition rule_type := close (npis rule_fields (NSort 2)) eq_refl.
Definition rule := close (nlams rule_fields rule_body) eq_refl.
Definition Rule X c := napps (NClosed rule) [X;c].
Definition RuleFamily X := NApp (NClosed rule) X.
Theorem rule_type_sorted : Typed ε rule_type (𝓤 5).
Proof. RkCheck.certify_with 2048. Qed.
Theorem rule_typed : Typed ε rule rule_type.
Proof. RkCheck.certify_with 2048. Qed.

(** A separately supplied All package yields handlers, but the operation
    neither constructs All nor puts a semantic branch into admission. *)
Definition adapter_fields := [(0,L);(10,Assignment);(40,CD.All C (NVar 0) (RuleFamily (NVar 10)))].
Definition selected_rule c g := napps (NClosed CD.eliminate)
  [C;NVar 0;c;g;RuleFamily (NVar 10);NVar 40].
Definition adapt0_type := close (npis adapter_fields (Fact (NVar 10) (NVar 0))) eq_refl.
Definition adapt1_type := close (npis adapter_fields (Unary (NVar 10) (NVar 0))) eq_refl.
Definition adapt2_type := close (npis adapter_fields (Binary (NVar 10) (NVar 0))) eq_refl.
Definition adapt0 := close (nlams (adapter_fields++[(30,A);(31,Guard (NVar 0) (Clause0 (NVar 30)))])
  (NApp (selected_rule (Clause0 (NVar 30)) (NVar 31)) (NClosed unit))) eq_refl.
Definition adapt1 := close (nlams (adapter_fields++[(30,A);(31,A);
  (32,Guard (NVar 0) (Clause1 (NVar 30) (NVar 31)));(33,NApp (NVar 10) (NVar 30))])
  (NApp (selected_rule (Clause1 (NVar 30) (NVar 31)) (NVar 32)) (NVar 33))) eq_refl.
Definition adapt2 := close (nlams (adapter_fields++[(30,A);(31,A);(32,A);
  (33,Guard (NVar 0) (Clause2 (NVar 30) (NVar 31) (NVar 32)));
  (34,NApp (NVar 10) (NVar 30));(35,NApp (NVar 10) (NVar 31))])
  (napps (selected_rule (Clause2 (NVar 30) (NVar 31) (NVar 32)) (NVar 33)) [NVar 34;NVar 35])) eq_refl.
Theorem adapt0_type_sorted : Typed ε adapt0_type (𝓤 7).
Proof. RkCheck.certify_with 4096. Qed.
Theorem adapt1_type_sorted : Typed ε adapt1_type (𝓤 7).
Proof. RkCheck.certify_with 4096. Qed.
Theorem adapt2_type_sorted : Typed ε adapt2_type (𝓤 7).
Proof. RkCheck.certify_with 4096. Qed.
Theorem adapt0_typed : Typed ε adapt0 adapt0_type.
Proof. RkCheck.certify_with 4096. Qed.
Theorem adapt1_typed : Typed ε adapt1 adapt1_type.
Proof. RkCheck.certify_with 4096. Qed.
Theorem adapt2_typed : Typed ε adapt2 adapt2_type.
Proof. RkCheck.certify_with 4096. Qed.

Definition rule_family_at {n} (X : Term nat n) := app (lift_closed rule) X.
Definition rule_at {n} (X c : Term nat n) := app (rule_family_at X) c.
Definition all_at {n} (cs X : Term nat n) :=
  NB.apply_spine (lift_closed CD.all) [RC.clause_at;cs;rule_family_at X].
Definition adapt0_at {n} (cs X a : Term nat n) := NB.apply_spine (lift_closed adapt0) [cs;X;a].
Definition adapt1_at {n} (cs X a : Term nat n) := NB.apply_spine (lift_closed adapt1) [cs;X;a].
Definition adapt2_at {n} (cs X a : Term nat n) := NB.apply_spine (lift_closed adapt2) [cs;X;a].
Theorem rule_family_at_typed {n} (G : Ctx nat n) X : Typed G X (Arrow RC.raw (𝓤 1)) ->
  Typed G (rule_family_at X) (Arrow RC.clause_at (𝓤 2)).
Proof.
  intro HX; change (Typed G (NB.apply_spine (lift_closed rule) [X]) (Arrow RC.clause_at (𝓤 2))).
  eapply NB.named_spine_application with (fields:=[(10,Assignment)]) (e:=fun _=>None)
    (body:=NPi 2 C (NSort 2)).
  - eapply NB.named_spine_cons; [reflexivity|exact HX|constructor].
  - exact (NT.evaluate_close (npis rule_fields (NSort 2)) eq_refl n (fun _=>None)).
  - reflexivity.
  - apply lift_closed_typed,rule_typed.
Qed.
Theorem rule_at_sorted {n} (G : Ctx nat n) X c :
  Typed G X (Arrow RC.raw (𝓤 1)) -> Typed G c RC.clause_at -> Typed G (rule_at X c) (𝓤 2).
Proof. intros HX HC; apply arrow_application with (A:=RC.clause_at);
  [apply rule_family_at_typed,HX|exact HC]. Qed.
Theorem adapt0_at_typed {n} (G : Ctx nat n) cs X a :
  Typed G cs (RC.list_at 4 RC.clause_at) -> Typed G X (Arrow RC.raw (𝓤 1)) ->
  Typed G a (all_at cs X) -> Typed G (adapt0_at cs X a) (fact_at cs X).
Proof.
  intros Hcs HX Ha; unfold adapt0_at.
  eapply NB.named_spine_application with (fields:=adapter_fields) (e:=fun _=>None)
    (body:=Fact (NVar 10) (NVar 0)).
  - eapply NB.named_spine_cons; [reflexivity|exact Hcs|].
    eapply NB.named_spine_cons; [reflexivity|exact HX|].
    eapply NB.named_spine_cons; [reflexivity|exact Ha|constructor].
  - exact (NT.evaluate_close (npis adapter_fields (Fact (NVar 10) (NVar 0))) eq_refl n (fun _=>None)).
  - reflexivity.
  - apply lift_closed_typed,adapt0_typed.
Qed.
Theorem adapt1_at_typed {n} (G : Ctx nat n) cs X a :
  Typed G cs (RC.list_at 4 RC.clause_at) -> Typed G X (Arrow RC.raw (𝓤 1)) ->
  Typed G a (all_at cs X) -> Typed G (adapt1_at cs X a) (unary_at cs X).
Proof.
  intros Hcs HX Ha; unfold adapt1_at.
  eapply NB.named_spine_application with (fields:=adapter_fields) (e:=fun _=>None)
    (body:=Unary (NVar 10) (NVar 0)).
  - eapply NB.named_spine_cons; [reflexivity|exact Hcs|].
    eapply NB.named_spine_cons; [reflexivity|exact HX|].
    eapply NB.named_spine_cons; [reflexivity|exact Ha|constructor].
  - exact (NT.evaluate_close (npis adapter_fields (Unary (NVar 10) (NVar 0))) eq_refl n (fun _=>None)).
  - reflexivity.
  - apply lift_closed_typed,adapt1_typed.
Qed.
Theorem adapt2_at_typed {n} (G : Ctx nat n) cs X a :
  Typed G cs (RC.list_at 4 RC.clause_at) -> Typed G X (Arrow RC.raw (𝓤 1)) ->
  Typed G a (all_at cs X) -> Typed G (adapt2_at cs X a) (binary_at cs X).
Proof.
  intros Hcs HX Ha; unfold adapt2_at.
  eapply NB.named_spine_application with (fields:=adapter_fields) (e:=fun _=>None)
    (body:=Binary (NVar 10) (NVar 0)).
  - eapply NB.named_spine_cons; [reflexivity|exact Hcs|].
    eapply NB.named_spine_cons; [reflexivity|exact HX|].
    eapply NB.named_spine_cons; [reflexivity|exact Ha|constructor].
  - exact (NT.evaluate_close (npis adapter_fields (Binary (NVar 10) (NVar 0))) eq_refl n (fun _=>None)).
  - reflexivity.
  - apply lift_closed_typed,adapt2_typed.
Qed.

(** Literal computation in arbitrary scopes, retaining every guard. *)
Theorem node0_fold_beta {n} (cs h g X f u b : Term nat n) :
  reduces_to nat n (NB.apply_spine (node0_at cs h g) [X;f;u;b]) (NB.apply_spine f [h;g]).
Proof.
  unfold node0_at; rewrite <- NB.apply_spine_append; unfold node0.
  eapply RC.closed_spine_reduce; [repeat constructor|reflexivity].
Qed.
Theorem node1_fold_beta {n} (cs p h g pp X f u b : Term nat n) :
  reduces_to nat n (NB.apply_spine (node1_at cs p h g pp) [X;f;u;b])
    (NB.apply_spine u [p;h;g;NB.apply_spine pp [X;f;u;b]]).
Proof.
  unfold node1_at; rewrite <- NB.apply_spine_append; unfold node1.
  eapply RC.closed_spine_reduce; [repeat constructor|reflexivity].
Qed.
Theorem node2_fold_beta {n} (cs p q h g pp pq X f u b : Term nat n) :
  reduces_to nat n (NB.apply_spine (node2_at cs p q h g pp pq) [X;f;u;b])
    (NB.apply_spine b [p;q;h;g;NB.apply_spine pp [X;f;u;b];NB.apply_spine pq [X;f;u;b]]).
Proof.
  unfold node2_at; rewrite <- NB.apply_spine_append; unfold node2.
  eapply RC.closed_spine_reduce; [repeat constructor|reflexivity].
Qed.
Theorem consume_beta {n} (cs h X f u b p : Term nat n) :
  reduces_to nat n (consume_at cs h X f u b p) (NB.apply_spine p [X;f;u;b]).
Proof. unfold consume_at,consume; eapply RC.closed_spine_reduce; [repeat constructor|reflexivity]. Qed.

Definition rule_env {n} (X : Term nat n) := NT.update (fun _=>None) 10 X.
Definition rule0_at {n} (X : Term nat n) := RC.open_term (rule0 (NVar 10)) (rule_env X) eq_refl.
Definition rule1_at {n} (X : Term nat n) := RC.open_term (rule1 (NVar 10)) (rule_env X) eq_refl.
Definition rule2_at {n} (X : Term nat n) := RC.open_term (rule2 (NVar 10)) (rule_env X) eq_refl.
Theorem rule_dispatch_beta {n} (X c : Term nat n) :
  reduces_to nat n (rule_at X c)
    (NB.apply_spine c [𝓤 2;rule0_at X;rule1_at X;rule2_at X]).
Proof.
  change (reduces_to nat n (NB.apply_spine (lift_closed rule) [X;c])
    (NB.apply_spine c [𝓤 2;rule0_at X;rule1_at X;rule2_at X])).
  unfold rule; eapply RC.closed_spine_reduce; [repeat constructor|reflexivity].
Qed.
Theorem rule0_beta {n} (X h : Term nat n) :
  reduces_to nat n (rule_at X (RC.fact h)) (Arrow (lift_closed one) (app X h)).
Proof.
  eapply rtc_trans; [apply rule_dispatch_beta|].
  eapply rtc_trans; [apply RC.clause0_beta|].
  eapply RC.named_spine_reduce with (fields:=[(30,A)]) (e:=rule_env X) (args:=[h])
    (body:=nArrow (NClosed one) (NApp (NVar 10) (NVar 30))).
  - repeat constructor.
  - apply RC.open_term_evaluates.
  - reflexivity.
Qed.
Theorem rule1_beta {n} (X p h : Term nat n) :
  reduces_to nat n (rule_at X (RC.unary p h)) (Arrow (app X p) (app X h)).
Proof.
  eapply rtc_trans; [apply rule_dispatch_beta|].
  eapply rtc_trans; [apply RC.clause1_beta|].
  eapply RC.named_spine_reduce with (fields:=[(30,A);(31,A)]) (e:=rule_env X) (args:=[p;h])
    (body:=nArrow (NApp (NVar 10) (NVar 30)) (NApp (NVar 10) (NVar 31))).
  - repeat constructor.
  - apply RC.open_term_evaluates.
  - reflexivity.
Qed.
Theorem rule2_beta {n} (X p q h : Term nat n) :
  reduces_to nat n (rule_at X (RC.binary p q h)) (Arrow (app X p) (Arrow (app X q) (app X h))).
Proof.
  eapply rtc_trans; [apply rule_dispatch_beta|].
  eapply rtc_trans; [apply RC.clause2_beta|].
  eapply RC.named_spine_reduce with (fields:=[(30,A);(31,A);(32,A)]) (e:=rule_env X) (args:=[p;q;h])
    (body:=nArrow (NApp (NVar 10) (NVar 30)) (nArrow (NApp (NVar 10) (NVar 31)) (NApp (NVar 10) (NVar 32)))).
  - repeat constructor.
  - apply RC.open_term_evaluates.
  - reflexivity.
Qed.

Definition selected_rule_at {n} (cs X a c g : Term nat n) :=
  NB.apply_spine (lift_closed CD.eliminate) [RC.clause_at;cs;c;g;rule_family_at X;a].
Theorem adapt0_beta {n} (cs X a h g : Term nat n) :
  reduces_to nat n (NB.apply_spine (adapt0_at cs X a) [h;g])
    (app (selected_rule_at cs X a (RC.fact h) g) (lift_closed unit)).
Proof.
  unfold adapt0_at; rewrite <- NB.apply_spine_append; unfold adapt0.
  eapply RC.closed_spine_reduce; [repeat constructor|reflexivity].
Qed.
Theorem adapt1_beta {n} (cs X a p h g xp : Term nat n) :
  reduces_to nat n (NB.apply_spine (adapt1_at cs X a) [p;h;g;xp])
    (app (selected_rule_at cs X a (RC.unary p h) g) xp).
Proof.
  unfold adapt1_at; rewrite <- NB.apply_spine_append; unfold adapt1.
  eapply RC.closed_spine_reduce; [repeat constructor|reflexivity].
Qed.
Theorem adapt2_beta {n} (cs X a p q h g xp xq : Term nat n) :
  reduces_to nat n (NB.apply_spine (adapt2_at cs X a) [p;q;h;g;xp;xq])
    (app (app (selected_rule_at cs X a (RC.binary p q h) g) xp) xq).
Proof.
  unfold adapt2_at; rewrite <- NB.apply_spine_append; unfold adapt2.
  eapply RC.closed_spine_reduce; [repeat constructor|reflexivity].
Qed.

End GuardedClauseAlgebra.
