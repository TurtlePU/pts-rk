(** A coded mixed history uses one sequence for the number of newly
    exposed functional heads and another for the returned classifier grades.
    Their sum stays below the initial grade at every index. *)
From Stdlib Require Import Lists.List.
From PTSrk.SelfConsistency Require Import StructuralCodes ElementaryArithmeticSyntax ElementaryArithmetic ArithmeticLogicalDeductions ArithmeticEquality
 ArithmeticOrderDeductions ArithmeticAdditionOrder ArithmeticSuccessorDeductions ArithmeticAdditionCancellation ArithmeticCallBounds
 ArithmeticCheckerProgram ArithmeticFormulaActions ArithmeticSourceModelWitnesses ArithmeticSourceStageSelection ArithmeticBoundedDigits ArithmeticBoundedDigitSubstitution
 ArithmeticClauseFormula ArithmeticQuantifierBlocks ArithmeticBoundedQuantifierBlocks ArithmeticUniversalBlocks ArithmeticBoundedClauseSyntax ArithmeticGroundHornSyntax
 ArithmeticLocalAssignments ArithmeticNormalHistoryNodeSyntax ArithmeticNormalHistoryTraversal ArithmeticGuardedReturnedGrade ArithmeticGuardedReturnPlateau ArithmeticGuardedMixedCharge ArithmeticHereditaryNormalSetup
 ArithmeticCapturedLowerEntry ArithmeticTypedSourceTransfer ArithmeticTypedEnvironmentSyntax.
Module ArithmeticGuardedMixedChain.
Import ListNotations StructuralCodes ElementaryArithmeticSyntax.ElementaryArithmeticSyntax ElementaryArithmetic.ElementaryArithmetic
 ArithmeticLogicalDeductions.ArithmeticLogicalDeductions ArithmeticEquality.ArithmeticEquality ArithmeticOrderDeductions.ArithmeticOrderDeductions
 ArithmeticCheckerProgram.ArithmeticCheckerProgram ArithmeticHereditaryNormalSetup.ArithmeticHereditaryNormalSetup.
Local Abbreviation rn:=rename_term.
Local Abbreviation mv:=ArithmeticSourceModelWitnesses.extends.
Local Abbreviation dg:=ArithmeticBoundedDigits.digitF.
Local Abbreviation up:=ArithmeticClauseFormula.up.
Local Abbreviation row:=ArithmeticCapturedLowerEntry.row.
Local Abbreviation inc:=ArithmeticTypedSourceTransfer.includes.
Local Abbreviation lam:=(binary TLam).
Local Abbreviation pi:=(binary TPi).
Local Abbreviation lambda:=ArithmeticTypedEnvironmentSyntax.lambda.
Local Abbreviation count:=ArithmeticGuardedMixedCharge.count.
Local Abbreviation head:=ArithmeticGuardedMixedCharge.head.
Record link G k l i j:=Link {
 source:parameters; target:parameters; observer:parameters; old:nat->term; new:nat->term;
 body:term; raw:term; trace:term; raw_type:term; type_trace:term;
 body1:term; raw1:term; trace1:term; raw_type1:term; type_trace1:term;
 charged:bool; domain:term; returned:term; ann:term; child:term;
 checked:derives G (conditions target); common:derives G (conditions observer);
 old_in:derives G (inc source observer); new_in:derives G (inc target observer);
 first:derives G (row source old body raw trace raw_type type_trace);
 second:derives G (row target new body1 raw1 trace1 raw_type1 type_trace1);
 operator_eq:derives G (Eq (old 5)(lam (new 3) body1));
 result_eq:derives G (Eq (new 5)(lam domain returned));shape:derives G (head charged body1 ann child);
 depth:derives G (Eq(old 0)(new 0));ctx:derives G (Eq(old 1)(new 1));classifier:derives G (Eq(old 6)(pi(new 3)(new 4)));
 old_grade:derives G (Eq (old 10) i);new_grade:derives G (Eq (new 10) j);counter:derives G (Eq (count charged k) l)}.
Definition budget G k l i j (L:link G k l i j):derives G (Le (Add l j)(Add k i)).
Proof.
 destruct L as [P Q Z s t b x h y d c X H Y D ch A u B v mq mz ip iq r r1 operator ret shape dep ctx ct g0 g1 num].
 assert (pay:derives G (ArithmeticGuardedMixedCharge.paid ch k (s 10)(t 10))).
 { apply ArithmeticGuardedMixedCharge.step;destruct ch.
   - exact (ArithmeticGuardedReturnPlateau.strict G P Q Z s t b x h y d c X H Y D mz ip iq r r1 dep ctx ct A u mq shape ret).
   - exact (and_right _ _ _ (ArithmeticGuardedReturnPlateau.next G P Q Z s t b x h y d c X H Y D mz ip iq r r1 dep ctx ct)). }
 eapply right_equality;[apply addition;[apply eq_reflexivity|exact g0]|eapply left_equality;[apply addition;[exact num|exact g1]|exact pay]].
Qed.
Definition point C T w n r i k a:=Imp (Le i n)(Imp (dg C w i k)(Imp (dg T w i a)(Le(Add k a) r))).
Lemma point_ren C T w n r i k a f:rename_formula f(point C T w n r i k a)=point(rn f C)(rn f T)(rn f w)(rn f n)(rn f r)(rn f i)(rn f k)(rn f a).
Proof. unfold point;cbn [rename_formula rename_term];rewrite !ArithmeticBoundedDigitSubstitution.bounded_digit_rename;reflexivity. Qed.
Lemma point_sub C T w n r i k a f:subst_formula f(point C T w n r i k a)=point(subst_term f C)(subst_term f T)(subst_term f w)(subst_term f n)(subst_term f r)(subst_term f i)(subst_term f k)(subst_term f a).
Proof. unfold point;cbn [subst_formula subst_term];rewrite !ArithmeticBoundedDigitSubstitution.bounded_digit_subst;reflexivity. Qed.
Definition level C T w n r i:=ArithmeticBoundedQuantifierBlocks.alls 2 (Exp w) (point (up 2 C)(up 2 T)(up 2 w)(up 2 n)(up 2 r)(up 2 i)(Var 1)(Var 0)).
Definition property C T w n r:=level (shift_term C)(shift_term T)(shift_term w)(shift_term n)(shift_term r)(Var 0).
Lemma level_ren C T w n r i f:rename_formula f(level C T w n r i)=level(rn f C)(rn f T)(rn f w)(rn f n)(rn f r)(rn f i).
Proof. unfold level;rewrite ArithmeticBoundedClauseSyntax.all_block_rename,point_ren,!ArithmeticBoundedClauseSyntax.up_rename;reflexivity. Qed.
Lemma level_sub C T w n r i f:subst_formula f(level C T w n r i)=level(subst_term f C)(subst_term f T)(subst_term f w)(subst_term f n)(subst_term f r)(subst_term f i).
Proof. unfold level;rewrite ArithmeticUniversalBlocks.block_subst,point_sub,!ArithmeticGroundHornSyntax.lifted_up;reflexivity. Qed.
Lemma inst_property C T w n r i:inst i (property C T w n r)=level C T w n r i.
Proof. unfold inst,property;rewrite level_sub,!instantiate_shift_term;reflexivity. Qed.
Lemma next_property C T w n r:subst_formula next_subst(property C T w n r)=level(shift_term C)(shift_term T)(shift_term w)(shift_term n)(shift_term r)(Succ(Var 0)).
Proof. unfold property;rewrite level_sub,!ArithmeticOrderDeductions.next_shift;reflexivity. Qed.
Definition use G C T w n r i k a (L:derives G (level C T w n r i))(I:derives G (Le i n))(K:derives G (dg C w i k))(D:derives G (dg T w i a)):derives G (Le (Add k a) r).
Proof. pose (s:=fun j:nat=>match j with O=>a|_=>k end).
 assert (B:forall j,j<2->derives G (Le (s j)(Exp w))) by (intros [|j] _;[exact (ArithmeticNormalHistoryNodeSyntax.digit_range _ _ _ _ _ D)|exact (ArithmeticNormalHistoryNodeSyntax.digit_range _ _ _ _ _ K)]).
 pose proof (ArithmeticUniversalBlocks.assigned 2 G _ _ s B L) as v.
 rewrite point_sub,!ArithmeticLocalAssignments.assign_up in v;exact (imp_elim _ _ _ (imp_elim _ _ _ (imp_elim _ _ _ v I) K) D). Qed.
Definition build G C T w n r i (go:forall J f k a,mv G J f->derives J (Le (rn f i)(rn f n))->derives J (dg (rn f C)(rn f w)(rn f i) k)->derives J (dg (rn f T)(rn f w)(rn f i) a)->derives J (Le(Add k a)(rn f r))):derives G (level C T w n r i).
Proof. apply ArithmeticBoundedQuantifierBlocks.introduce,imp_intro,imp_intro,imp_intro;apply (go _ (fun i=>2+i)(Var 1)(Var 0));[intros A X;do 3 apply under;apply ArithmeticBoundedQuantifierBlocks.push;exact X|do 2 apply under;apply here|apply under,here|apply here]. Qed.
Definition edges G C T w n:=forall J f i k a,mv G J f->derives J (Le (Succ i)(rn f n))->derives J (dg (rn f C)(rn f w)(Succ i) k)->derives J (dg (rn f T)(rn f w)(Succ i) a)->
 forall X,(forall K g l b,mv J K g->derives K (dg (rn g(rn f C))(rn g(rn f w))(rn g i) l)->derives K (dg (rn g(rn f T))(rn g(rn f w))(rn g i) b)->link K l (rn g k) b (rn g a)->derives K (rename_formula g X))->derives J X.
Theorem bound G C T w n r i k a (start:derives G (dg C w Zero Zero))(D:derives G (dg T w Zero r))(E:edges G C T w n)
 (I:derives G (Le i n))(counted:derives G (dg C w i k))(L:derives G (dg T w i a)):derives G (Le (Add k a) r).
Proof.
 assert (all:derives G (All(property C T w n r))).
 { apply induct;[apply ArithmeticBoundedQuantifierBlocks.alls_bounded;unfold point;repeat first [apply bounded_imp|apply ArithmeticBoundedDigits.digit_bounded|constructor]|rewrite inst_property|rewrite next_property;apply all_intro,imp_intro].
   - apply build;intros J f l b m _ c0 d0;pose proof (m _ D) as first;pose proof (m _ start) as zero0;rewrite ArithmeticBoundedDigitSubstitution.bounded_digit_rename in first,zero0.
     eapply left_equality;[apply addition;[apply symmetry;exact (ArithmeticNormalHistoryTraversal.digit_unique _ _ _ _ _ _ c0 zero0)|apply symmetry;exact (ArithmeticNormalHistoryTraversal.digit_unique _ _ _ _ _ _ d0 first)]|].
     eapply left_equality;[apply symmetry,ArithmeticAdditionOrder.left_zero|apply reflexive].
   - match goal with |-derives ?J _=>assert (m:mv G J S) by (intros X V;apply under,renaming;exact V) end.
     apply build;intros J f l b k0 range cnt dig;pose (v:=ArithmeticSourceStageSelection.compose _ _ _ _ _ m k0).
     eapply (E J (fun i=>f(S i)) (rn f (Var 0)) l b v);[rewrite <-(rename_term_comp n f S);exact range|rewrite <-(rename_term_comp C f S),<-(rename_term_comp w f S);exact cnt|rewrite <-(rename_term_comp T f S),<-(rename_term_comp w f S);exact dig|].
     intros K g l0 b0 mk oldc oldr edge;pose proof (mk _ (k0 _ (here (map shift_formula G) (property C T w n r)))) as prev;unfold property in prev;rewrite !level_ren in prev.
     rewrite <-(rename_term_comp C f S),<-(rename_term_comp w f S) in oldc;rewrite <-(rename_term_comp T f S),<-(rename_term_comp w f S) in oldr.
     assert (sm:derives K (Le (rn g(rn f(Var 0)))(rn g(rn f(shift_term n))))) by (apply ArithmeticCallBounds.forget_successor;exact (mk _ range)).
     eapply transitive;[exact (budget _ _ _ _ _ edge)|exact (use _ _ _ _ _ _ _ _ _ prev sm oldc oldr)]. }
 pose proof (all_elim _ _ i all) as q;rewrite inst_property in q;exact (use _ _ _ _ _ _ _ _ _ q I counted L).
Qed.
End ArithmeticGuardedMixedChain.
Print Assumptions ArithmeticGuardedMixedChain.bound.
