(** Original PTS formation witnesses for the two numerical fields of each
    product and lambda. The conclusion uses the manuscript's marked terms,
    forgetful map, head and peak. *)
From Stdlib Require Import Arith.PeanoNat Lia.
From PTSrk Require Import -(notations) Syntax.
From PTSrk Require Import Context Typing Ranks Inversions Preservation.
From PTSrk.NormalizationComplexity Require Import RedexRanks Greedy Safety AutomaticBound.
From Interpretation_of_R Require Import DirectRKernel DirectRCommonCodes DirectRStructural DirectRLogic.
From ManuscriptWeakHead Require Import TaggedSyntax ScopedEvaluation ActiveLabels DegreePass OriginalEndpoint.
From FiniteReflection Require Diagram.
From CutTransfer Require Transfer.
From Pi1Limits Require Import GroundDegree GroundDegreeNormal GroundDegreeSearch
 GroundDegreeStock GroundDegreeArithmetic GroundDegreeCases.
Import DirectRKernel.Core.
Unset Implicit Arguments.

Inductive labels : forall {n}, Ctx nat n -> Term nat n -> marked n -> Prop :=
| at_sort n (G:Ctx nat n) i : labels G (𝓤 i) (msort i)
| at_variable n (G:Ctx nat n) i : labels G (var i) (mvar i)
| at_product n (G:Ctx nat n) A B a b ma mb :
  Typed G A (𝓤 a) -> Typed (G & A) B (𝓤 b) ->
  labels G A ma -> labels (G & A) B mb ->
  labels G (Π A B) (mpi a b (subject ma) (subject mb))
| at_lambda n (G:Ctx nat n) A s B a b ma ms :
  Typed G A (𝓤 a) -> Typed (G & A) s B -> Typed (G & A) B (𝓤 b) ->
  labels G A ma -> labels (G & A) s ms ->
  labels G (lam A s) (mlam a b (subject ma) ms)
| at_application n (G:Ctx nat n) f u mf mu :
  labels G f mf -> labels G u mu -> labels G (app f u) (mapp mf mu).

Lemma mark_original {n} (t:Term nat n) : forall G T,
 @wf nat RankSorts n G -> Typed G t T -> exists m, labels G t m.
Proof.
 induction t as [n i|n A left B right|n i|n A left s right|n f left u right];
   intros G T wfG typed.
 - eexists; constructor.
 - destruct (Π_inversion RankSorts _ _ _ typed) as (a & b & q & rule & dom & cod & eq).
   destruct (left _ _ wfG dom) as [ma tagA].
   destruct (right _ _ (wf_cons _ wfG dom) cod) as [mb tagB].
   eexists; eapply at_product; eassumption.
 - eexists; constructor.
 - destruct (λ_inversion RankSorts _ _ _ typed) as (a & B & dom & body & eq).
   pose proof (wf_cons _ wfG dom) as ext.
   destruct (type_is_correct _ _ body ext) as [b cod].
   destruct (left _ _ wfG dom) as [ma tagA]. destruct (right _ _ ext body) as [ms tagS].
   eexists; eapply at_lambda; eassumption.
 - destruct (app_inversion RankSorts _ _ _ typed) as (A & B & fn & arg & eq).
   destruct (left _ _ wfG fn) as [mf tagF]. destruct (right _ _ wfG arg) as [mu tagU].
   eexists; eapply at_application; eassumption.
Qed.

Lemma recovered {n} G (t:Term nat n) m (tag:labels G t m) : forget (subject m)=t.
Proof. induction tag; cbn [subject forget]; congruence. Qed.

Fixpoint lambda_max {n} (m:marked n) :=
 match m with
 | mlam a b A body => Nat.max (rank a b) (lambda_max body)
 | mapp f u => Nat.max (lambda_max f) (lambda_max u)
 | _ => 0
 end.

Lemma label_bound {n} G (t:Term nat n) m (tag:labels G t m) d :
 live G t d -> lambda_max m<=d.
Proof.
 induction tag; cbn [live lambda_max]; try lia.
 - intros [lim inner]. apply Nat.max_lub; [|exact (IHtag2 inner)].
   apply lim. exists (Π A B); exact (conj (tLam H H0) (tPi H H1)).
 - intros [_ [fn arg]]. apply Nat.max_lub; auto.
Qed.

Lemma peak_bound {n} (m:marked n) : Nat.max (head m) (peak m)<=lambda_max m.
Proof. induction m; cbn [head peak lambda_max] in *; lia. Qed.

Lemma inside_live {n} (t:Term nat n) : forall G d, inside G t d -> live G t d.
Proof. induction t; cbn [inside live]; intros G d h; intuition. Qed.

Theorem family_labels k :
 exists m, labels ε (refuter k) m /\ forget (subject m)=refuter k /\
 Nat.max (head m) (peak m)<=14.
Proof.
 destruct (closed_refutation k) as [typed [[ranks nodes] redex]].
 destruct (mark_original _ _ _ wf_empty typed) as [m tag].
 exists m; split; [exact tag|]. split; [exact (recovered _ _ _ tag)|].
 eapply Nat.le_trans; [apply peak_bound|eapply label_bound; [exact tag|now apply inside_live]].
Qed.

Theorem refuter_labels b p k (bad:~Diagram.T.den k 0 p) :
 let u:=normal_proof (proj1_sig (@Transfer.refute b p k bad)) in
 Typed ε u (classifier b p) /\ RedexBound ε u 0 /\
 exists m, labels ε u m /\ forget (subject m)=u /\ lambda_max m<=degree b p.
Proof.
 destruct (counterdiagram b p k bad) as [path [typed [normal [lim redex]]]].
 split; [exact typed|]. split; [exact redex|].
 destruct (mark_original _ _ _ wf_empty typed) as [m tag].
 exists m; split; [exact tag|]. split; [exact (recovered _ _ _ tag)|exact (label_bound _ _ _ tag _ lim)].
Qed.

(** Apply to the particular inhabitant, with its syntax left untouched.
    Its conservative rank is a single standard integer for this input. *)
Definition application_degree b p (t:Term nat 0) := Nat.max (degree b p) (conservativeRank t).

Theorem apply_refutation b p t (inhabitant:Typed ε t (Transfer.diagram_type b p))
 k (bad:~Diagram.T.den k 0 p) :
 let u:=normal_proof (proj1_sig (@Transfer.refute b p k bad)) in
 let d:=application_degree b p t in
 Typed ε (app u t) CommonCodes.Bottom /\ RedexBound ε (app u t) d /\
 exists m, labels ε (app u t) m /\ forget (subject m)=app u t /\ lambda_max m<=d.
Proof.
 destruct (refuter_labels b p k bad) as [fn [normal [mf [tagF [exactF smallF]]]]].
 set (u:=normal_proof (proj1_sig (@Transfer.refute b p k bad))) in *.
 set (d:=application_degree b p t).
 assert (term:Typed ε (app u t) CommonCodes.Bottom).
 { apply (Structural.arrow_application ε u t (Transfer.diagram_type b p) CommonCodes.Bottom);
     [exact fn|exact inhabitant]. }
 assert (formed:Typed ε (classifier b p) (𝓤 (degree b p))).
 { apply formation; intros i; inversion i. }
 split; [exact term|]. split.
 - apply safe_to_bound. split.
   + eapply bound_to_safe; [constructor|exact fn|eapply redex_bound_monotone; [exact normal|lia]].
   + split.
     * eapply bound_to_safe; [constructor|exact inhabitant|].
       eapply redex_bound_monotone; [exact (conservative_rank_sound _ _ inhabitant)|apply Nat.le_max_r].
     * intros h r hr. pose proof (type_rank_unique ε u r (degree b p) wf_empty hr
         (ex_intro _ _ (conj fn formed))) as eq. subst r. apply Nat.le_max_l.
 - destruct (mark_original _ _ _ wf_empty inhabitant) as [mt tagT].
   exists (mapp mf mt). assert (tag:labels ε (app u t) (mapp mf mt)) by (constructor; assumption).
   split; [exact tag|]. split; [exact (recovered _ _ _ tag)|].
   apply Nat.max_le_compat; [exact smallF|].
   exact (label_bound _ _ _ tagT _ (inside_live _ _ _ (proj2 (fixed_bound _ _ inhabitant)))).
Qed.

Print Assumptions family_labels.
Print Assumptions refuter_labels.
Print Assumptions apply_refutation.
