(** A successful untyped hereditary worker at one fixed rank already grows
    faster than a tower whose height is the binary length of the source.
    All lambda annotations are the original literal sort zero. *)
From Stdlib Require Import Arith.PeanoNat Lia.
From PTSrk Require Import AbstractRewriting Syntax Context Typing Reduction DefEq Inversions Ranks.
From PTSrk.NormalizationComplexity Require Import Greedy Bounds.
From PTSrk.SelfConsistency Require Import PositiveNormalizationReadbackWorkers NormalFormAlgebra.
Module WorkerBodyUntypedSpines.
Import PositiveNormalizationReadbackWorkers.PositiveNormalizationReadbackWorkers NormalFormAlgebra.NormalFormAlgebra.
Fixpoint iterate {n} (i:Fin n) m (x:Term nat n):Term nat n:=
 match m with 0=>x | S k=>app (var i) (iterate i k x) end.
Definition power {n} (i:Fin n) m:Term nat n:=lam (𝓤 0) (iterate (fsucc i) m (var fzero)).
Definition church {n} m:Term nat n:=lam (𝓤 0) (power fzero m).
Definition exponent {n}:Term nat n:=lam (𝓤 0) (app (var fzero) (church 2)).
Definition tower_step {n}:Term nat n:=lam (𝓤 0) (app (app (var fzero) exponent) (church 2)).

Lemma neutral r n (f u:Term nat n) : isLambda f=false -> apply_nf r n f u=Some (app f u).
Proof. destruct r;[apply base_neutral|apply app_neutral]. Qed.
Lemma beta r n (a:Term nat n) (b:Term nat (S n)) u :
 apply_nf (S r) n (lam a b) u=replace_nf r b (@push nat 0 n u).
Proof. apply (subst_nf_replace r 0 n b u). Qed.
Lemma replacement_app r k n (f u:Term nat k) (sigma:Fin k->Term nat n) F U :
 replace_nf r f sigma=Some F -> replace_nf r u sigma=Some U ->
 replace_nf r (app f u) sigma=apply_nf r n F U.
Proof. intros HF HU;unfold replace_nf in *;cbn [replace_form];rewrite HF,HU;reflexivity. Qed.
Lemma bind r k n (t:Term nat (S k)) (sigma:Fin k->Term nat n) u :
 replace_nf r t (transpose sigma)=Some u -> replace_nf r (lam (𝓤 0) t) sigma=Some (lam (𝓤 0) u).
Proof. intro H;unfold replace_nf in *;cbn [replace_form];rewrite H;reflexivity. Qed.
Lemma rename_iter n k (ren:Fin n->Fin k) i m x :
 rename ren (iterate i m x)=iterate (ren i) m (rename ren x).
Proof. induction m;cbn [iterate rename];congruence. Qed.
Lemma shift_power n (i:Fin n) m : shift (power i m)=power (fsucc i) m.
Proof. unfold shift,power;cbn [rename];rewrite rename_iter;reflexivity. Qed.
Lemma shift_church n m : shift (@church n m)=church m.
Proof. unfold shift,church,power;cbn [rename];rewrite rename_iter;reflexivity. Qed.
Lemma iterate_plus n (i:Fin n) m l x : iterate i m (iterate i l x)=iterate i (m+l) x.
Proof. induction m;cbn [Nat.add iterate];congruence. Qed.
Lemma replace_iter r k n (sigma:Fin k->Term nat n) i j m t u : sigma i=var j -> replace_nf r t sigma=Some u ->
 replace_nf r (iterate i m t) sigma=Some (iterate j m u).
Proof. intros F X;induction m;[exact X|]. cbn [iterate];rewrite (replacement_app r k n (var i) (iterate i m t) sigma (var j) (iterate j m u) (f_equal Some F) IHm);apply neutral;reflexivity. Qed.
Lemma power_application r n (i:Fin n) m u : apply_nf (S r) n (power i m) u=Some (iterate i m u).
Proof. unfold power;rewrite beta;apply replace_iter;reflexivity. Qed.
Lemma church_copy r k n m (sigma:Fin k->Term nat n) : replace_nf r (church m) sigma=Some (church m).
Proof. apply bind,bind,replace_iter;reflexivity. Qed.
Lemma double_var r n (i:Fin n) : apply_nf (S r) n (church 2) (var i)=Some (power i 2).
Proof. unfold church,power at 1;rewrite beta;apply bind;apply replace_iter;reflexivity. Qed.
Lemma double_power r n (i:Fin n) m : apply_nf (S (S r)) n (church 2) (power i m)=Some (power i (m+m)).
Proof.
 unfold church at 1;rewrite beta;unfold power at 1 3;apply bind.
 set (sigma:=transpose (@push nat 0 n (power i m))).
 assert (head:replace_nf (S r) (var (fsucc fzero)) sigma=Some (power (fsucc i) m)).
 { change (Some (shift (power i m))=Some (power (fsucc i) m));rewrite shift_power;reflexivity. }
 cbn [iterate];erewrite replacement_app;[|exact head|erewrite replacement_app;[apply power_application|exact head|reflexivity]].
 rewrite power_application,iterate_plus;reflexivity.
Qed.
Lemma double_iter r k n (sigma:Fin k->Term nat n) i z j m :
 sigma i=church 2 -> sigma z=var j ->
 replace_nf (S (S r)) (iterate i (S m) (var z)) sigma=Some (power j (2^(S m))).
Proof.
 intros F Z;induction m.
 - cbn [iterate];erewrite replacement_app;[apply double_var|exact (f_equal Some F)|exact (f_equal Some Z)].
 - change (replace_nf (S (S r)) (app (var i) (iterate i (S m) (var z))) sigma=Some (power j (2^S (S m)))).
   erewrite replacement_app;[|exact (f_equal Some F)|exact IHm].
   replace (2^S (S m)) with (2^S m+2^S m) by (change (2^S m+2^S m=2*(2^S m));lia).
   apply double_power.
Qed.
Lemma church_exponent r n m : apply_nf (S (S (S r))) n (church (S m)) (church 2)=Some (church (2^(S m))).
Proof. unfold church at 1;rewrite beta;unfold church at 2;unfold power at 1;apply bind.
 apply double_iter;[change (shift (church 2)=@church (S n) 2);rewrite !shift_church;reflexivity|reflexivity]. Qed.
Lemma shift_exponent n : shift (@exponent n)=exponent.
Proof. reflexivity. Qed.
Lemma exponent_copy r k n (sigma:Fin k->Term nat n) : replace_nf r exponent sigma=Some exponent.
Proof. unfold exponent;apply bind;erewrite replacement_app;[apply neutral;reflexivity|reflexivity|apply church_copy]. Qed.
Lemma exponent_application r n m : apply_nf (S (S (S (S r)))) n exponent (church (S m))=Some (church (2^S m)).
Proof. unfold exponent;rewrite beta;erewrite replacement_app;[apply church_exponent|reflexivity|apply church_copy]. Qed.
Fixpoint spine {n} m (x:Term nat n):=match m with 0=>x|S k=>app (spine k x) (church 2) end.
Lemma no_lambda n m (i:Fin n) : isLambda (spine m (var i))=false.
Proof. destruct m;reflexivity. Qed.
Lemma neutral_exponent r n (f:Term nat n) : isLambda f=false ->
 apply_nf (S r) n exponent f=Some (app f (church 2)).
Proof. intro E;unfold exponent;rewrite beta;erewrite replacement_app;[apply neutral;exact E|reflexivity|apply church_copy]. Qed.
Lemma exponent_iter r k n (sigma:Fin k->Term nat n) i z j m : sigma i=exponent -> sigma z=var j ->
 replace_nf (S r) (iterate i m (var z)) sigma=Some (spine m (var j)).
Proof.
 intros F Z;induction m;[exact (f_equal Some Z)|]. cbn [iterate spine].
 erewrite replacement_app;[apply neutral_exponent,no_lambda|exact (f_equal Some F)|exact IHm].
Qed.
Lemma church_spine r n m : apply_nf (S (S r)) n (church m) exponent=Some (lam (𝓤 0) (spine m (var fzero))).
Proof. unfold church;rewrite beta;unfold power;apply bind;apply exponent_iter;[apply shift_exponent|reflexivity]. Qed.
Lemma tower_positive m : 0<tower m 2.
Proof. destruct m;cbn [tower];[lia|pose proof (Nat.pow_nonzero 2 (tower m 2) ltac:(lia));lia]. Qed.
Lemma run_spine r n k (sigma:Fin k->Term nat n) z m : sigma z=church 2 ->
 replace_nf (S (S (S r))) (spine m (var z)) sigma=Some (church (tower m 2)).
Proof.
 intro Z;induction m;[exact (f_equal Some Z)|]. cbn [tower spine].
 erewrite replacement_app;[|exact IHm|apply church_copy].
 destruct (tower m 2) as [|v] eqn:E;[pose proof (tower_positive m);lia|apply church_exponent].
Qed.
Lemma step_application r n m : apply_nf (S (S (S (S (S r))))) n tower_step (church m)=Some (church (tower m 2)).
Proof.
 unfold tower_step;rewrite beta;erewrite replacement_app;[|erewrite replacement_app;[apply church_spine|reflexivity|apply exponent_copy]|apply church_copy].
 rewrite beta;apply run_spine;reflexivity.
Qed.
Lemma step_copy r k n (sigma:Fin k->Term nat n) : replace_nf r tower_step sigma=Some tower_step.
Proof.
 unfold tower_step;apply bind;erewrite replacement_app;[apply neutral;reflexivity| |apply church_copy].
 erewrite replacement_app;[apply neutral;reflexivity|reflexivity|apply exponent_copy].
Qed.
Fixpoint source {n} k:Term nat n:=match k with 0=>church 2|S j=>app exponent (source j) end.
Lemma exponential_source r n k : replace_nf (S (S (S (S r)))) (@source n k) (fun i=>var i)=Some (church (tower k 2)).
Proof.
 induction k;[apply church_copy|]. cbn [source tower].
 erewrite replacement_app;[|apply exponent_copy|exact IHk].
 destruct (tower k 2) as [|m] eqn:E;[pose proof (tower_positive k);lia|apply exponent_application].
Qed.
Definition family k:Term nat 0:=app tower_step (source k).
Theorem fixed_rank_five k : replace_nf 5 (family k) (fun i=>var i)=Some (church (tower (tower k 2) 2)).
Proof. unfold family;erewrite replacement_app;[apply (step_application 0)|apply step_copy|apply (exponential_source 1)]. Qed.
Lemma source_nodes n k : nodes (@source n k)=nodes (@church n 2)+k*S (nodes (@exponent n)).
Proof. induction k;cbn [source nodes Nat.mul];lia. Qed.
Lemma output_nodes n m : nodes (@church n m)=5+2*m.
Proof.
 assert (it:forall l (i:Fin l) k (u:Term nat l),nodes (iterate i k u)=2*k+nodes u).
 { intros l i k;induction k;intros;cbn [iterate nodes];[lia|rewrite IHk;lia]. }
 unfold church,power;cbn [nodes];rewrite it;cbn [nodes];lia.
Qed.
Theorem linear_source k : nodes (family k)=S (nodes (@tower_step 0)+nodes (@church 0 2)+k*S (nodes (@exponent 0))).
Proof. unfold family;cbn [nodes];rewrite source_nodes;lia. Qed.
Theorem no_typing k (A:Term nat 0) : ~ @Typing.typ nat RankSorts 0 ε (family k) A.
Proof.
 intro H;unfold family in H.
 apply app_inversion in H as [U [V [H _]]].
 unfold tower_step in H;apply λ_inversion in H as [i [B [_ [H _]]]].
 apply app_inversion in H as [U' [V' [H _]]]. apply app_inversion in H as [U'' [V'' [H _]]].
 apply var_inversion in H;apply def_equiv_prop in H as [z [left right]].
 apply rtc_Π_repr in left as [p [q ->]].
 change (RTC (step nat 1) (𝓤 0) (Π p q)) in right.
 inversion right;subst;match goal with F:step _ _ (𝓤 _) _|-_=>inversion F end.
Qed.
End WorkerBodyUntypedSpines.
Print Assumptions WorkerBodyUntypedSpines.fixed_rank_five.
Print Assumptions WorkerBodyUntypedSpines.linear_source.
Print Assumptions WorkerBodyUntypedSpines.output_nodes.
Print Assumptions WorkerBodyUntypedSpines.no_typing.
