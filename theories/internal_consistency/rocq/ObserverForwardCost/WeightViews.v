(** Read the cost children at the exact witness constructor. A lambda proof
    can never be an application proof with a valid argument domain. *)
From Stdlib Require Import List Lia.
From ManuscriptObservationCost Require Import MassView.
From ObserverExpansion Require Domain.
From PTSrk.SelfConsistency Require Import ArithmeticCallCongruence ArithmeticTreeDeductions ArithmeticCallBounds ArithmeticFactTransport.
From ObserverForwardCost Require Import CostLinks.
Import ListNotations StructuralCodes ElementaryArithmeticSyntax.ElementaryArithmeticSyntax ElementaryArithmetic.ElementaryArithmetic
 ArithmeticTreeCodes.ArithmeticTreeCodes ArithmeticCheckerProgram.ArithmeticCheckerProgram ArithmeticCheckerFacts.ArithmeticCheckerFacts
 ArithmeticLogicalDeductions.ArithmeticLogicalDeductions ArithmeticEquality.ArithmeticEquality ArithmeticOrderDeductions.ArithmeticOrderDeductions.
Local Abbreviation rn:=rename_term.
Local Abbreviation absw:=(unary CAbstraction).
Local Ltac tag_clash x y H:=apply false_elim;eapply imp_elim;[|exact H];apply (ArithmeticCallBounds.numeral_distinct (tag_number x) (tag_number y));discriminate.
Local Ltac small H tag:=apply false_elim;eapply (ArithmeticTreeDeductions.pair_small _ _ _ (tag_number tag) ltac:(cbn;lia));exact H.
Lemma bad_bank G c xs d p k (M:derives G (CostProgram.model (carrier c) (table c)))
 (W:derives G (weight c false xs d p k)) (E:derives G (Eq xs (atom CAbstraction))):derives G Bot.
Proof.
 eapply (Views.inspect G (carrier c) Zero Zero (table c) false false false [xs;d;p;k] _ M W);
 intros i I J f mv F C;destruct i;cbn [Views.group In] in I;try solve [exfalso;intuition discriminate];
 pose (bad:=ArithmeticEquality.transitivity _ _ _ _ (F 0) (mv _ E)).
 - tag_clash GEmpty CAbstraction bad.
 - small bad CAbstraction.
Qed.
Lemma valid_domain G V R m H xs (md:derives G (ObservationProgram.model V R m H))
 (X:derives G (fact H (Succ V) Context [xs])):derives G (Not (Eq (atom CAbstraction) xs)).
Proof. eapply Domain.split_domain;[exact md|exact X| |].
 - intros J f mv E;apply imp_intro;eapply imp_elim;[apply (ArithmeticCallBounds.numeral_distinct (tag_number GEmpty) (tag_number CAbstraction));discriminate|].
   eapply ArithmeticEquality.transitivity;[apply under;exact E|apply symmetry,here].
 - intros J f l r mv E _ _;apply imp_intro;eapply (ArithmeticTreeDeductions.pair_small _ _ _ (tag_number CAbstraction) ltac:(cbn;lia));
   eapply ArithmeticEquality.transitivity;[apply under;exact E|apply symmetry,here].
Qed.
Lemma variable G c q p k Z (M:derives G (CostProgram.model (carrier c) (table c)))
 (W:derives G (weight c true q (atom CVar) p k))
 (go:forall J f,CostProgram.mv G J f->derives J (mass (act (rn f) c) true (rn f q) (rn f p))->derives J (Eq (rn f p) (rn f k))->derives J (rename_formula f Z)):derives G Z.
Proof.
 eapply (Views.inspect G (carrier c) Zero Zero (table c) false false true [q;atom CVar;p;k] _ M W);
 intros i I J f mv F C;destruct i;cbn [Views.group In] in I;try solve [exfalso;intuition discriminate].
 - tag_clash CSort CVar (F 1).
 - apply (go J f mv);[|eapply ArithmeticEquality.transitivity;[apply symmetry;exact (F 2)|exact (F 3)]].
   eapply (ArithmeticFactTransport.transport _ _ _ _ [Var 0;Var 1]);[split;[exact (F 0)|split;[exact (F 2)|exact tt]]|exact (C 0 _ _ eq_refl)].
 - small (F 1) CVar.
 - small (F 1) CVar.
Qed.
Lemma lambda G c xs q d p k Z (M:derives G (CostProgram.model (carrier c) (table c)))
 (W:derives G (weight c true (pair_term xs q) (absw d) p k))
 (go:forall J f x m h,CostProgram.mv G J f->
 derives J (Eq (mass_arrow x m) (rn f p))->derives J (Eq (Add (mass_arrow x m) h) (rn f k))->
 derives J (mass (act (rn f) c) false (rn f xs) x)->derives J (weight (act (rn f) c) true (rn f q) (rn f d) m h)->
 derives J (rename_formula f Z)):derives G Z.
Proof.
 eapply (Views.inspect G (carrier c) Zero Zero (table c) false false true [pair_term xs q;absw d;p;k] _ M W);
 intros i I J f mv F C;destruct i;cbn [Views.group In] in I;try solve [exfalso;intuition discriminate].
 - small (symmetry _ _ _ (F 1)) CSort.
 - small (symmetry _ _ _ (F 1)) CVar.
 - apply (go J f (Var 3) (Var 4) (Var 5) mv);[exact (F 2)|exact (F 3)| |].
   + eapply (ArithmeticFactTransport.transport _ _ _ _ [Var 0;Var 3]);[|exact (C 0 _ _ eq_refl)].
     split;[exact (ArithmeticPairDeductions.first _ _ _ _ _ (F 0))|split;[apply eq_reflexivity|exact tt]].
   + eapply (ArithmeticFactTransport.transport _ _ _ _ [Var 1;Var 2;Var 4;Var 5]);[|exact (C 1 _ _ eq_refl)].
     repeat split;first [exact (ArithmeticPairDeductions.second _ _ _ _ _ (F 0))|exact (ArithmeticPairDeductions.second _ _ _ _ _ (F 1))|apply eq_reflexivity|exact tt].
 - apply false_elim;eapply (bad_bank J (act (rn f) c));[exact (eq_rect _ (derives J) (mv _ M) _ (CostProgram.model_ren _ _ f))|exact (C 2 _ _ eq_refl)|exact (ArithmeticPairDeductions.first _ _ _ _ _ (F 1))].
Qed.
Lemma application G c xs q d ds p k Z (M:derives G (CostProgram.model (carrier c) (table c)))
 (D:derives G (Not (Eq (atom CAbstraction) xs))) (W:derives G (weight c true q (pair_term xs (pair_term d ds)) p k))
 (go:forall J f x h j,CostProgram.mv G J f->derives J (Eq (cost_app (rn f p) h j) (rn f k))->
 derives J (mass (act (rn f) c) true (rn f q) (rn f p))->
 derives J (weight (act (rn f) c) true (pair_term (rn f xs) (rn f q)) (rn f d) (mass_arrow x (rn f p)) h)->
 derives J (weight (act (rn f) c) false (rn f xs) (rn f ds) x j)->derives J (rename_formula f Z)):derives G Z.
Proof.
 eapply (Views.inspect G (carrier c) Zero Zero (table c) false false true [q;pair_term xs (pair_term d ds);p;k] _ M W);
 intros i I J f mv F C;destruct i;cbn [Views.group In] in I;try solve [exfalso;intuition discriminate].
 - small (symmetry _ _ _ (F 1)) CSort.
 - small (symmetry _ _ _ (F 1)) CVar.
 - apply false_elim;eapply imp_elim;[exact (mv _ D)|exact (ArithmeticPairDeductions.first _ _ _ _ _ (F 1))].
 - pose (dom:=ArithmeticPairDeductions.first _ _ _ _ _ (F 1)). pose (inner:=ArithmeticPairDeductions.second _ _ _ _ _ (F 1)).
   apply (go J f (Var 5) (Var 6) (Var 7) mv).
   + eapply ArithmeticEquality.transitivity;[apply addition_left,symmetry;exact (F 2)|exact (F 3)].
   + eapply (ArithmeticFactTransport.transport _ _ _ _ [Var 0;Var 4]);[|exact (C 0 _ _ eq_refl)]. repeat split;first [exact (F 0)|exact (F 2)|exact tt].
   + eapply (ArithmeticFactTransport.transport _ _ _ _ [pair_term (Var 1) (Var 0);Var 2;mass_arrow (Var 5) (Var 4);Var 6]);[|exact (C 1 _ _ eq_refl)].
     repeat split;first [apply ArithmeticCallCongruence.pair_equal;[exact dom|exact (F 0)]|exact (ArithmeticPairDeductions.first _ _ _ _ _ inner)|apply successor,addition_right;exact (F 2)|apply eq_reflexivity|exact tt].
   + eapply (ArithmeticFactTransport.transport _ _ _ _ [Var 1;Var 3;Var 5;Var 7]);[|exact (C 2 _ _ eq_refl)].
     repeat split;first [exact dom|exact (ArithmeticPairDeductions.second _ _ _ _ _ inner)|apply eq_reflexivity|exact tt].
Qed.
Lemma cons G c q xs d ds p k Z (M:derives G (CostProgram.model (carrier c) (table c)))
 (W:derives G (weight c false (pair_term q xs) (pair_term d ds) p k))
 (go:forall J f v x h j,CostProgram.mv G J f->derives J (Eq (Add v x) (rn f p))->derives J (Eq (Add h j) (rn f k))->
 derives J (weight (act (rn f) c) true (rn f q) (rn f d) v h)->derives J (weight (act (rn f) c) false (rn f xs) (rn f ds) x j)->derives J (rename_formula f Z)):derives G Z.
Proof. eapply (Views.inspect G (carrier c) Zero Zero (table c) false false false [pair_term q xs;pair_term d ds;p;k] _ M W);
 intros i I J f mv F C;destruct i;cbn [Views.group In] in I;try solve [exfalso;intuition discriminate].
 - small (symmetry _ _ _ (F 1)) GEmpty.
 - apply (go J f (Var 4) (Var 5) (Var 6) (Var 7) mv);[exact (F 2)|exact (F 3)| |].
   + eapply (ArithmeticFactTransport.transport _ _ _ _ [Var 0;Var 2;Var 4;Var 6]);[|exact (C 0 _ _ eq_refl)].
     repeat split;first [exact (ArithmeticPairDeductions.first _ _ _ _ _ (F 0))|exact (ArithmeticPairDeductions.first _ _ _ _ _ (F 1))|apply eq_reflexivity|exact tt].
   + eapply (ArithmeticFactTransport.transport _ _ _ _ [Var 1;Var 3;Var 5;Var 7]);[|exact (C 1 _ _ eq_refl)].
     repeat split;first [exact (ArithmeticPairDeductions.second _ _ _ _ _ (F 0))|exact (ArithmeticPairDeductions.second _ _ _ _ _ (F 1))|apply eq_reflexivity|exact tt].
Qed.
Print Assumptions lambda.
Print Assumptions application.
Print Assumptions cons.
