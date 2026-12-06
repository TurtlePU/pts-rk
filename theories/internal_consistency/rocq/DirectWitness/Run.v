(** One original-PTS type for the evaluation graph. An inhabitant folds its
    finite evaluation into any motive closed under the eleven instruction
    rules. Both the program and the input occur in the index. *)
From Stdlib Require Import Lists.List Arith.PeanoNat.
From Equations Require Import Equations.
From PTSrk Require Import -(notations) Syntax.
From PTSrk Require Import Context Ranks Typing.
From Interpretation_of_R Require Import DirectRCommonCodes DirectRKernel DirectRCheck DirectRStructural.
From PTSrk.NormalizationComplexity Require Import Morphisms.
From PTSrk.SelfConsistency Require Import HeadConversionCheck.
From DirectWitness Require Import Machine Graph.
Import ListNotations CommonCodes Core Structural.
Local Abbreviation v := NVar.
Definition fields := [(20,NSort 0);(21,v 20);(22,nArrow (v 20) (nArrow (v 20) (v 20)))].
Definition cell := close (npis fields (v 20)) eq_refl.
Definition empty := close (nlams fields (v 21)) eq_refl.
Definition C := NClosed cell.
Definition node_term := close (nlams ([(0,C);(1,C)] ++ fields)
 (napps (v 22) [napps (v 0) (map v [20;21;22]); napps (v 1) (map v [20;21;22])])) eq_refl.
Definition nodeN x y := napps (NClosed node_term) [x;y].
Definition cell_at {n} := @lift_closed n cell.
Definition combine {n} (x y:Term nat n) := app (app (lift_closed node_term) x) y.
Fixpoint quote t : Term nat 0 := match t with
 | tip => empty | fork l r => combine (quote l) (quote r) end.
Lemma cell_rank : Typed ε cell (𝓤 2).
Proof. RkCheck.certify_with 256. Qed.
Lemma node_typed : Typed ε node_term (Arrow cell (Arrow cell cell)).
Proof. RkCheck.certify_with 256. Qed.
Lemma quote_typed t : Typed ε (quote t) cell.
Proof.
 induction t; cbn [quote]; [RkCheck.certify_with 256|].
 unfold combine. rewrite lift_closed_zero.
 eapply arrow_application; [eapply arrow_application; [apply node_typed|exact IHt1]|exact IHt2].
Qed.
Fixpoint pattern p (rho:nat->named) := match p with
 | lit x => NClosed (quote x) | arg i => rho i | node a b => nodeN (pattern a rho) (pattern b rho) end.
Definition ntag r := match r with identity=>40|constant=>41|head0=>42|tail0=>43
 |head2=>44|tail2=>45|both=>46|compose=>47|loop_nil=>48|loop_zero=>49|loop_succ=>50 end.
Definition args r := seq 0 (arity (schema r)).
Definition hypotheses r := seq 10 (length (earlier (schema r))).
Definition data_args r := map (fun i=>(i,C)) (args r).
Definition judgment p := NApp (v 30) (pattern p v).
Definition rule_type r := npis (data_args r)
 (fold_right nArrow (judgment (conclusion (schema r))) (map judgment (earlier (schema r)))).
Definition cases := (30,nArrow C (NSort 1)) :: map (fun r=>(ntag r,rule_type r)) ops.
Definition family := close (NLam 70 C (npis cases (NApp (v 30) (v 70)))) eq_refl.
Definition proof_at {n} (q:Term nat n) := app (lift_closed family) q.
Definition proofN x := NApp (NClosed family) x.
Definition inputs := map (fun f => v (fst f)) cases.
Definition constructor r :=
 let clause := schema r in
 nlams (List.combine (hypotheses r) (map (fun p=>proofN (pattern p v)) (earlier clause)) ++ cases)
 (napps (v (ntag r)) (map v (args r) ++ map (fun j=>napps (v j) inputs) (hypotheses r))).
Lemma family_typed : Typed ε family (Arrow cell (𝓤 4)).
Proof. RkCheck.certify_with 2048. Qed.

(** Seven data variables suffice for the largest instruction. Check each open
    constructor once. Original substitution specializes it to any ground
    instruction instance, regardless of the size of its arguments. *)
Fixpoint context k : Ctx nat k := match k with
 | 0 => ε | S j => context j & cell_at end.
Definition names := [0;1;2;3;4;5;6].
Definition compile_open e : Term nat 7 :=
 match assemble e names with Some t => t | None => 𝓤 0 end.
Definition variable i := compile_open (v i).
Fixpoint interpret {n} (rho:nat -> Term nat n) p := match p with
 | lit x => lift_closed (quote x) | arg i => rho i
 | node a b => combine (interpret rho a) (interpret rho b) end.
Definition implication {n} (rho:nat -> Term nat n) r :=
 fold_right Arrow (proof_at (interpret rho (conclusion (schema r))))
 (map (fun p=>proof_at (interpret rho p)) (earlier (schema r))).
Lemma constructor_checked r :
 Typed (context 7) (compile_open (constructor r)) (implication variable r).
Proof.
 destruct r. all: eapply (HeadConversionCheck.infer_from_sorted 256);
 [apply (RkCheck.check_ctx_sound 256); vm_compute; reflexivity
 |eapply (HeadConversionCheck.infer_sound 256); [apply (RkCheck.check_ctx_sound 256); vm_compute; reflexivity|vm_compute; reflexivity]
 |vm_compute; reflexivity].
Qed.

Fixpoint number {n} (i:Fin n) := match i with fzero=>0|fsucc j=>S(number j) end.
Definition values xs i := quote (nth i xs tip).
Lemma context_type k (i:Fin k) : context k !! i = cell_at.
Proof.
 induction i as [k|k i IH].
 - change (shift (@cell_at k) = @cell_at (S k)). symmetry; apply lift_closed_shift.
 - change (shift (context k !! i) = @cell_at (S k)). rewrite IH. symmetry; apply lift_closed_shift.
Qed.
Lemma specialize_rule r xs :
 Typed ε (replace (fun i=>values xs (number i)) (compile_open (constructor r)))
    (implication (values xs) r).
Proof.
 pose proof (typing_replace _ _ _ (constructor_checked r) 0 ε
     (fun i => values xs (number i))) as H.
 specialize (H ltac:(intro i; rewrite context_type; unfold cell_at;
   rewrite replace_lift_closed,lift_closed_zero; apply quote_typed)).
 destruct r; cbn [implication schema earlier conclusion map fold_right interpret] in *;
 repeat rewrite replace_arrow in H; unfold proof_at,combine in *;
 repeat rewrite replace_application in H; repeat rewrite replace_lift_closed in H;
 exact H.
Qed.
Lemma fill_quote p xs : interpret (values xs) p = quote (fill p xs).
Proof.
 induction p; cbn [interpret fill quote]; [apply lift_closed_zero|reflexivity|now rewrite IHp1,IHp2].
Qed.
Definition certified q := {t:Term nat 0 | Typed ε t (proof_at (quote q))}.
Fixpoint supply xs ps q f
  (H:Typed ε f (fold_right Arrow (proof_at (quote q)) (map (fun p=>proof_at (quote (fill p xs))) ps)))
  (premises:proofs certified xs ps) : certified q.
Proof.
 destruct ps as [|p ps]; [exact (exist _ f H)|].
 destruct premises as [[w W] rest]. exact (supply xs ps q (app f w) (arrow_application _ _ _ _ _ H W) rest).
Defined.
Definition introduce r xs (length_ok:length xs=arity (schema r))
  (premises:proofs certified xs (earlier (schema r))) : certified (fill (conclusion (schema r)) xs).
Proof.
 pose proof (specialize_rule r xs) as H. unfold implication in H. rewrite fill_quote in H.
 erewrite map_ext in H by (intro; rewrite fill_quote; reflexivity).
 exact (supply xs _ _ _ H premises).
Defined.
Definition evaluation p x := evaluate certified introduce p x.
Print Assumptions family_typed.
Print Assumptions constructor_checked.
Print Assumptions evaluation.
