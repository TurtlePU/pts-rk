(** A genuinely typed closed application with a binder-consistent decoration.
    The exposed function at its outer application is a newly returned lambda.
    Both interface equations fail for these numerical labels. *)
From Stdlib Require Import Arith.PeanoNat Lia.
From PTSrk Require Import Syntax Context Typing Ranks.
From PTSrk.NormalizationComplexity Require Import Greedy.
From PTSrk.SelfConsistency Require Import StructuralCodes WorkerBodyLabelledDescent WorkerBodyRankInequalityObstruction.
Module WorkerBodyTypedRankMismatch.
Import StructuralCodes WorkerBodyLabelledDescent.WorkerBodyLabelledDescent.
Local Abbreviation erase:=WorkerBodyRankInequalityObstruction.erase.
Definition U {n}:Term nat n:=𝓤 0.
Definition arrow {n}:Term nat n:=Π U U.
Definition identity {n}:Term nat n:=lam U (var fzero).
Definition function {n}:Term nat n:=app (lam arrow (var fzero)) identity.
Definition source:Term nat 0:=app function U.
Lemma arrow_sorted {n} (D:Ctx nat n):typ D arrow (𝓤 1).
Proof. eapply (typ_Π 0 0);constructor || reflexivity;reflexivity. Qed.
Lemma id_typed {n} (D:Ctx nat n):typ D identity arrow.
Proof. apply (typ_λ 0);[constructor;reflexivity|change (typ (D & U) (var fzero) ((D & U) !! fzero));apply typ_var]. Qed.
Lemma operator_typed {n} (D:Ctx nat n):typ D function arrow.
Proof.
 change (typ D function (subst arrow identity));apply (typ_app arrow).
 - apply (typ_λ 1);[apply arrow_sorted|change (typ (D & arrow) (var fzero) ((D & arrow) !! fzero));apply typ_var].
 - apply id_typed.
Qed.
Theorem typed:typ ε source U.
Proof. change (typ ε source (subst U U));apply (typ_app U);[apply operator_typed|constructor;reflexivity]. Qed.
Definition id_stamp:=abstraction 2 1 (sort 0) (variable 0 1).
Definition function_stamp:=application 2 (abstraction 3 2 (product 0 (sort 0) (sort 0)) (variable 0 2)) id_stamp.
Definition stamp:=application 0 function_stamp (sort 0).
Theorem initial:erase stamp=encode_term source /\ ranked (fun _=>0) stamp /\ safe 3 stamp.
Proof. cbn [stamp function_stamp id_stamp safe ranked extend grade lambda];repeat split;intros;first [reflexivity|lia]. Qed.
Theorem first_beta:pass (fun _=>0) function_stamp id_stamp.
Proof.
 change (pass (fun _=>0) function_stamp (replace (single (fun _=>0) id_stamp) (variable 0 2))).
 apply pass_beta with (g:=3)(a:=2)(A:=product 0 (sort 0) (sort 0));repeat constructor.
Qed.
Theorem mismatched: grade (sort 0) <> 1 /\ grade (variable 0 1) <> grade stamp.
Proof. split;discriminate. Qed.
Theorem no_pass v:~pass (fun _=>0) stamp v.
Proof.
 unfold stamp,function_stamp,id_stamp;intro H;inversion H;subst.
 all: repeat match goal with
 | H:pass _ (application _ _ _) _ |- _=>inversion H;clear H;subst
 | H:pass _ (abstraction _ _ _ _) _ |- _=>inversion H;clear H;subst
 | H:pass _ (variable _ _) _ |- _=>inversion H;clear H;subst
 | H:pass _ (product _ _ _) _ |- _=>inversion H;clear H;subst
 | H:pass _ (sort _) _ |- _=>inversion H;clear H;subst end;cbn in *;congruence.
Qed.
Theorem actual:Greedy.greedy source=U.
Proof. reflexivity. Qed.
End WorkerBodyTypedRankMismatch.
Print Assumptions WorkerBodyTypedRankMismatch.typed.
Print Assumptions WorkerBodyTypedRankMismatch.no_pass.
