(** Right recursion for a possibly partial graph. One induction on the
    output suffices. Every predecessor output below comes from an existing
    graph row; the argument never asks for a successor at the top. *)
From Stdlib Require Import Lists.List Bool.Bool Arith.PeanoNat.
From Pi1Limits Require Import ForwardDeduction ForwardOrdinals ForwardInduction.
Import ListNotations.
Unset Implicit Arguments.

Definition sum (g:formula) i j k := h_instance g [Var i;Var j;Var k].
Definition reverse_at g z := All (All (Imp (sum g 1 0 (S (S z))) (sum g 0 1 (S (S z))))).
Definition smaller g z := All (Imp (mem (Var 0)(Var (S z))) (reverse_at g 0)).
Definition zero_clause g a b c := Imp (nat_at a) (Imp (empty (Var b))
 (Iff (sum g a b c) (Eq (Var c) (Var a)))).
Definition successor_clause g a b s c := Imp (successor (Var b)(Var s))
 (Iff (sum g a s c) (Ex (And (sum g (S a) (S b) 0) (successor (Var 0)(Var (S c)))))).

Section Proof.
Context (g:formula) (wg:formula_wf TH g=true) (sg:scoped 3 g=true).
Context (zero:forall a b c,Provable TH (zero_clause g a b c)).
Context (next:forall a b s c,Provable TH (successor_clause g a b s c)).
Local Notation D := h_context_derives.

Lemma zero_view G i j k (ni:D G (nat_at i)) (ej:D G (empty (Var j))) :
 D G (Iff (sum g i j k) (Eq (Var k)(Var i))).
Proof. exact (HC_mp (HC_mp (@HC_theorem G _ (zero i j k)) ni) ej). Qed.

Lemma advance G a b s c u (bs:D G (successor (Var b)(Var s)))
 (uc:D G (successor (Var u)(Var c))) (row:D G (sum g a b u)) : D G (sum g a s c).
Proof.
 pose proof (HC_mp (@HC_theorem G _ (next a b s c)) bs) as iff_row.
 eapply HC_mp;[exact (mmc_iff_right iff_row)|]. unfold sum in *. at_var u. exact (pair row uc).
Qed.

Lemma peel G a b s c (bs:D G (successor (Var b)(Var s))) (row:D G (sum g a s c)) :
 D G (Ex (And (sum g (S a) (S b) 0) (successor (Var 0)(Var (S c))))).
Proof. exact (HC_mp (mmc_iff_left (HC_mp (@HC_theorem G _ (next a b s c)) bs)) row). Qed.

Lemma apply_smaller G a b c z (ih:D G (smaller g z)) (cz:D G (mem (Var c)(Var z)))
 (row:D G (sum g a b c)) : D G (sum g b a c).
Proof.
 unfold smaller,reverse_at,sum in ih. use_at ih c at_c. pose proof (HC_mp at_c cz) as swap.
 use_at swap a first_arg. use_at first_arg b both. exact (HC_mp both row).
Qed.

Lemma move_output G a b c z (row:D G (sum g a b c)) (eq:D G (Eq (Var c)(Var z))) :
 D G (sum g a b z).
Proof.
 eapply (@transport G g [a;b;c] [a;b;z]);[exact wg| |exact row].
 intros [|[|[|k]]];cbn [name nth];try exact eq;apply mmc_eq_refl;reflexivity.
Qed.

Lemma zero_right G a b z (ih:D G (smaller g z)) (na:D G (nat_at a)) (nb:D G (nat_at b))
 (eb:D G (empty (Var b))) (row:D G (sum g a b z)) : D G (sum g b a z).
Proof.
 pose proof (HC_mp (mmc_iff_left (zero_view G a b z na eb)) row) as za.
 pose proof (natural_cases na) as alternatives.
 case_h alternatives part.
 - unfold smaller,reverse_at,sum,nat_at in *. open_h part prior.
   pose proof (mmc_and_right prior) as ua.
   pose proof (successor_member ua) as before.
   pose proof (natural_member na before) as nu.
   claim uz (mem (Var 0)(Var (S z))).
   { eapply (@transport _ (mem (Var 0)(Var 1)) [0;S a] [0;S z]);[reflexivity| |exact before].
     intros [|[|k]];cbn [name nth];try (apply mmc_eq_sym;exact za);apply mmc_eq_refl;reflexivity. }
   pose proof (HC_mp (mmc_iff_right (zero_view _ 0 (S b) 0 nu eb))
                 (@mmc_eq_refl _ (Var 0) eq_refl)) as lower.
   pose proof (apply_smaller _ 0 (S b) 0 (S z) ih uz lower) as swapped.
   eapply move_output;[exact (advance _ (S b) 0 (S a) (S a) 0 ua ua swapped)|apply mmc_eq_sym,za].
 - apply (HC_mp (mmc_iff_right (zero_view _ b a z nb part))).
   exact (mmc_eq_trans za (same_empty part eb)).
Qed.

Lemma zero_left G a b y z (ih:D G (smaller g z)) (ny:D G (nat_at y))
 (ea:D G (empty (Var a))) (bys:D G (successor (Var b)(Var y))) (row:D G (sum g a y z)) :
 D G (sum g y a z).
Proof.
 pose proof (natural_member ny (successor_member bys)) as nb.
 pose proof (peel _ a b y z bys row) as found.
 unfold smaller,reverse_at,sum,nat_at in *. open_h found prior.
 pose proof (mmc_and_left prior) as lower. pose proof (mmc_and_right prior) as cz.
 pose proof (apply_smaller _ (S a) (S b) 0 (S z) ih (successor_member cz) lower) as swapped.
 pose proof (HC_mp (mmc_iff_left (zero_view _ (S b) (S a) 0 nb ea)) swapped) as cb.
 exact (HC_mp (mmc_iff_right (zero_view _ (S y) (S a) (S z) ny ea))
   (same_predecessor cb cz bys)).
Qed.

Lemma two_successors G a x b y z (ih:D G (smaller g z))
 (trans:D G (transitive_at z)) (ax:D G (successor (Var a)(Var x)))
 (bys:D G (successor (Var b)(Var y))) (row:D G (sum g x y z)) : D G (sum g y x z).
Proof.
 pose proof (peel _ x b y z bys row) as found.
 unfold smaller,reverse_at,sum,transitive_at in *. open_h found prior.
 pose proof (mmc_and_left prior) as lower. pose proof (mmc_and_right prior) as cz.
 pose proof (successor_member cz) as before.
 pose proof (apply_smaller _ (S x) (S b) 0 (S z) ih before lower) as reversed.
 pose proof (peel _ (S b) (S a) (S x) 0 ax reversed) as found.
 use_at trans 0 inside. pose proof (HC_mp inside before) as sub.
 unfold sum in found. open_h found earlier.
 pose proof (mmc_and_left earlier) as inner. pose proof (mmc_and_right earlier) as wc.
 use_at sub 0 subrow.
 pose proof (apply_smaller _ (S(S b)) (S(S a)) 0 (S(S z)) ih
   (HC_mp subrow (successor_member wc)) inner) as middle.
 pose proof (advance _ (S(S a)) (S(S b)) (S(S y)) 1 0 bys wc middle) as rebuilt.
 pose proof (apply_smaller _ (S(S a)) (S(S y)) 1 (S(S z)) ih before rebuilt) as swapped.
 exact (advance _ (S(S y)) (S(S a)) (S(S x)) (S(S z)) 1 ax cz swapped).
Qed.
End Proof.
Print Assumptions two_successors.

Lemma motive_language g (wg:formula_wf TH g=true) : formula_wf TH (reverse_at g 0)=true.
Proof. unfold reverse_at,sum. language. Qed.
Lemma motive_scope g (sg:scoped 3 g=true) : scoped 1 (reverse_at g 0)=true.
Proof.
 unfold reverse_at,sum. cbn [scoped]. apply andb_true_iff;split.
 all: apply h_instance_scoped;[exact sg|repeat constructor].
Qed.
Lemma motive_at g i (sg:scoped 3 g=true) :
 at_index (reverse_at g 0) i = reverse_at g i.
Proof.
 unfold at_index,h_instance at 1. unfold reverse_at,sum.
 cbn [subst]. rewrite !h_instance_subst by exact sg.
 reflexivity.
Qed.

Definition natural_fields g := forall G x y z, h_context_derives G (sum g x y z) ->
 h_context_derives G (nat_at x) /\
 h_context_derives G (nat_at y) /\ h_context_derives G (nat_at z).

Theorem progress g (wg:formula_wf TH g=true) (sg:scoped 3 g=true)
 (zero:forall a b c,Provable TH (zero_clause g a b c))
 (next:forall a b s c,Provable TH (successor_clause g a b s c))
 (fields:natural_fields g) : Provable TH (step_formula (reverse_at g 0)).
Proof.
 unfold step_formula,members. rewrite !motive_at by exact sg.
 apply h_context_empty_provable,HC_generalize.
 unfold reverse_at,sum. intro_h ih. all_h. all_h. intro_h row.
 destruct (fields _ 1 0 2 row) as [nx [ny nz]].
 pose proof (natural_cases ny) as choices.
 case_h choices which.
 - unfold nat_at in *. open_h which prior. pose proof (mmc_and_right prior) as bys.
   pose proof (natural_cases nx) as options. case_h options branch.
   + open_h branch first_witness. pose proof (mmc_and_right first_witness) as ax.
     exact (two_successors g wg sg next _ 0 3 1 2 4 ih
       (mmc_and_left (mmc_and_left nz)) ax bys row).
   + exact (zero_left g wg sg zero next _ 2 0 1 3 ih ny branch bys row).
 - exact (zero_right g wg sg zero next _ 1 0 2 ih nx ny which row).
Qed.

Theorem commute g (wg:formula_wf TH g=true) (sg:scoped 3 g=true)
 (zero:forall a b c,Provable TH (zero_clause g a b c))
 (next:forall a b s c,Provable TH (successor_clause g a b s c))
 (fields:natural_fields g) (reg:Provable TH regularity) :
 Provable TH (Imp (sum g 2 1 0) (sum g 1 2 0)).
Proof.
 pose proof (at_transitive _ (motive_language _ wg) (motive_scope _ sg) reg
   (progress _ wg sg zero next fields)) as induction_rule.
 rewrite motive_at in induction_rule by exact sg.
 apply h_context_empty_provable. unfold sum. intro_h row.
 destruct (fields _ 2 1 0 row) as [_ [_ nz]].
 pose proof (HC_mp (@HC_theorem _ _ induction_rule) (mmc_and_left (mmc_and_left nz))) as rev.
 unfold reverse_at,sum in rev. use_at rev 2 left_arg. use_at left_arg 1 both.
 exact (HC_mp both row).
Qed.
Print Assumptions commute.
