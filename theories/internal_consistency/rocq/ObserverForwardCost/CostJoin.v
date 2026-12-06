(** The same factor works through both changing application children,
    through an abstraction, and through the entire list of demands. *)
From Stdlib Require Import List Lia.
From ManuscriptObservationCost Require Import Construct.
From ObserverForwardCost Require Import CostLinks WeightViews.
From PTSrk.SelfConsistency Require Import ArithmeticCallSyntax ArithmeticArgumentPruning ArithmeticBinaryConstructors.
Import ListNotations StructuralCodes ElementaryArithmeticSyntax.ElementaryArithmeticSyntax ElementaryArithmetic.ElementaryArithmetic
 ArithmeticTreeCodes.ArithmeticTreeCodes ArithmeticCheckerProgram.ArithmeticCheckerProgram ArithmeticCheckerFacts.ArithmeticCheckerFacts
 ArithmeticLogicalDeductions.ArithmeticLogicalDeductions ArithmeticEquality.ArithmeticEquality ArithmeticOrderDeductions.ArithmeticOrderDeductions.
Local Abbreviation rn:=rename_term.
Local Abbreviation sh:=shift_term.
Local Abbreviation absw:=(unary CAbstraction).
Lemma mass_equal G c b q d p p' lim (E:derives G (Eq p p')) (h:derives G (CostLinks.output c b q d p lim)):
 derives G (CostLinks.output c b q d p' lim).
Proof. pose proof (eq_subst G p p' (CostLinks.output (act sh c) b (sh q) (sh d) (Var 0) (sh lim))) as z;
 unfold inst in z;rewrite !output_sub,!instantiate_shift_term in z;destruct c;unfold act in z;cbn [CostLinks.carrier CostLinks.table CostLinks.factor] in z;rewrite !instantiate_shift_term in z;exact (z E h). Qed.
Ltac normalize h:=repeat first [rewrite ArithmeticCallSyntax.pair_rename in h|rewrite ArithmeticArgumentPruning.unary_rename in h|rewrite ArithmeticBinaryConstructors.binary_rename in h].
Ltac carry mv h:=let z:=fresh in pose proof (mv _ h) as z;
 rewrite ?link_ren,?output_ren,?funded_ren,?weight_ren,?mass_ren in z;cbn [rename_formula rename_term] in z;normalize z;clear h;rename z into h.
Ltac target:=rewrite output_ren;cbn [rename_term];repeat first [rewrite ArithmeticCallSyntax.pair_rename|rewrite ArithmeticArgumentPruning.unary_rename].
Ltac finish eqm:=first [eapply mass_equal;[exact eqm|]|idtac].
Definition reg (ls:list term) i:=nth i ls Zero.
Lemma lambda G V c xs q d e (M:derives G (funded V c)) (Q:derives G (Le (pair_term xs q) V))
 (D:derives G (Le (absw e) V)) (L:derives G (link c true q d e)):
 derives G (link c true (pair_term xs q) (absw d) (absw e)).
Proof. apply CostLinks.make;intros J f p k mv W;normalize W;rewrite ArithmeticCallSyntax.pair_rename,ArithmeticArgumentPruning.unary_rename.
 carry mv M;carry mv D;carry mv Q;carry mv L.
 eapply WeightViews.lambda;[exact (and_left _ _ _ M)|exact W|].
 intros K g x v h lift eqm eqk dom body;target;carry lift M;carry lift D;carry lift Q;carry lift L.
 pose (sub:=get _ _ _ _ _ _ _ _ L body).
 eapply open_output;[exact sub|];intros T o out push cost row;target.
 carry push M;carry push D;carry push Q;carry push eqm;carry push eqk;carry push dom.
 eapply mass_equal;[exact eqm|]. eapply (offer _ _ true _ _ _ _ (Add (mass_arrow (rn o x) (rn o v)) out)).
 - eapply right_equality;[apply multiplication_right;exact eqk|]. apply plus;[apply CostLinks.unit;exact (and_right _ _ _ (and_right _ _ _ M))|exact cost].
 - eapply (exact_row _ _ _ true _ _ _ _ CostProgram.lambda (reg [_;_;_;_;_;_]));[reflexivity|exact M|exact Q|exact D|exact (dom,(row,tt))].
Qed.
Lemma cons G V c q xs d ds e es (M:derives G (funded V c)) (Q:derives G (Le (pair_term q xs) V))
 (D:derives G (Le (pair_term e es) V)) (L:derives G (link c true q d e)) (R:derives G (link c false xs ds es)):
 derives G (link c false (pair_term q xs) (pair_term d ds) (pair_term e es)).
Proof. apply CostLinks.make;intros J f p k mv W;normalize W;rewrite !ArithmeticCallSyntax.pair_rename.
 carry mv M;carry mv D;carry mv Q;carry mv L;carry mv R.
 eapply WeightViews.cons;[exact (and_left _ _ _ M)|exact W|].
 intros K g v x h j lift eqm eqk fn tl;target;carry lift M;carry lift D;carry lift Q;carry lift L;carry lift R.
 pose (one:=get _ _ _ _ _ _ _ _ L fn). pose proof (get _ _ _ _ _ _ _ _ R tl) as two.
 eapply open_output;[exact one|];intros T o u push cost1 row1;target.
 carry push M;carry push D;carry push Q;carry push eqm;carry push eqk;carry push two.
 eapply open_output;[exact two|];intros S s w next cost2 row2;target.
 carry next M;carry next D;carry next Q;carry next eqm;carry next eqk;carry next cost1;carry next row1.
 eapply mass_equal;[exact eqm|]. eapply (offer _ _ false _ _ _ _ (Add (rn s u) w)).
 - eapply right_equality;[apply multiplication_right;exact eqk|]. apply plus;[exact cost1|exact cost2].
 - eapply (exact_row _ _ _ false _ _ _ _ CostProgram.more_args (reg [_;_;_;_;_;_;_;_]));[reflexivity|exact M|exact Q|exact D|exact (row1,(row2,tt))].
Qed.
Lemma application G V c q xs d ds e es (M:derives G (funded V c)) (Q:derives G (Le q V))
 (D:derives G (Le (pair_term xs (pair_term e es)) V)) (domain:derives G (Not (Eq (atom CAbstraction) xs)))
 (L:derives G (link c true (pair_term xs q) d e)) (R:derives G (link c false xs ds es)):
 derives G (link c true q (pair_term xs (pair_term d ds)) (pair_term xs (pair_term e es))).
Proof. apply CostLinks.make;intros J f p k mv W;normalize W;rewrite !ArithmeticCallSyntax.pair_rename.
 carry mv M;carry mv D;carry mv Q;carry mv L;carry mv R;carry mv domain.
 eapply WeightViews.application;[exact (and_left _ _ _ M)|exact domain|exact W|].
 intros K g x h j lift eqk fm fn tl;target;carry lift M;carry lift D;carry lift Q;carry lift L;carry lift R.
 pose (one:=get _ _ _ _ _ _ _ _ L fn). pose proof (get _ _ _ _ _ _ _ _ R tl) as two.
 eapply open_output;[exact one|];intros T o u push cost1 row1;target;normalize row1.
 carry push M;carry push D;carry push Q;carry push eqk;carry push two;carry push fm.
 eapply open_output;[exact two|];intros S s w next cost2 row2;target.
 carry next M;carry next D;carry next Q;carry next eqk;carry next cost1;carry next row1;carry next fm.
 eapply (offer _ _ true _ _ _ _ (cost_app (rn s (rn o (rn g p))) (rn s u) w)).
 - eapply right_equality;[apply multiplication_right;exact eqk|]. apply plus;[apply CostLinks.unit;exact (and_right _ _ _ (and_right _ _ _ M))|apply plus;[exact cost1|exact cost2]].
 - eapply (exact_row _ _ _ true _ _ _ _ CostProgram.application (reg [_;_;_;_;_;_;_;_]));[reflexivity|exact M|exact Q|exact D|exact (fm,(row1,(row2,tt)))].
Qed.
Print Assumptions application.
Print Assumptions lambda.

