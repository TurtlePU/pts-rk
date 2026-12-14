(** An internally indexed sequence of linked neutral-to-lambda returns has
    length at most its first domain grade. Each edge supplies the observed
    substitution rows. Its numerical decrease follows from their typings. *)
From Stdlib Require Import Lists.List.
From PTSrk.SelfConsistency Require Import StructuralCodes ElementaryArithmeticSyntax ElementaryArithmetic ArithmeticLogicalDeductions ArithmeticEquality
 ArithmeticOrderDeductions ArithmeticAdditionOrder ArithmeticSuccessorDeductions ArithmeticAdditionCancellation ArithmeticCallBounds
 ArithmeticCheckerProgram ArithmeticFormulaActions ArithmeticSourceModelWitnesses ArithmeticSourceStageSelection ArithmeticBoundedDigits ArithmeticBoundedDigitSubstitution
 ArithmeticClauseFormula ArithmeticQuantifierBlocks ArithmeticBoundedQuantifierBlocks ArithmeticUniversalBlocks ArithmeticBoundedClauseSyntax ArithmeticGroundHornSyntax
 ArithmeticLocalAssignments ArithmeticNormalHistoryNodeSyntax ArithmeticNormalHistoryTraversal ArithmeticGuardedReturnedGrade ArithmeticHereditaryNormalSetup
 ArithmeticCapturedLowerEntry ArithmeticTypedSourceTransfer ArithmeticTypedEnvironmentSyntax.
Module ArithmeticGuardedReturnChain.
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
Record link G i j:=Link {
 source:parameters; target:parameters; observer:parameters;
 old:nat->term; new:nat->term;
 body:term; raw:term; trace:term; raw_type:term; type_trace:term;
 body1:term; raw1:term; trace1:term; raw_type1:term; type_trace1:term;
 checked:derives G (conditions source); common:derives G (conditions observer);
 old_in:derives G (inc source observer); new_in:derives G (inc target observer);
 first:derives G (row source old body raw trace raw_type type_trace);
 second:derives G (row target new body1 raw1 trace1 raw_type1 type_trace1);
 neutral:derives G (Not(lambda body)); functional:derives G (Eq (old 5)(lam (new 3) body1));
 depth:derives G (Eq (old 0)(new 0)); context_eq:derives G (Eq (old 1)(new 1));
 classifier:derives G (Eq (old 6)(pi (new 3)(new 4)));
 old_number:derives G (Eq (old 8) i);new_number:derives G (Eq (new 8) j)}.
Definition drop G i j (L:link G i j):derives G (Le (Succ j) i).
Proof. destruct L as [P Q Z s t b x h y k c X H Y K0 m z ip iq r a nf fun0 d ctx cls gi gj].
 pose proof (ArithmeticGuardedReturnedGrade.next G P Q Z s t b x h y k (t 3) c c X H Y K0 m z ip iq r a nf fun0 d ctx cls) as pair.
 eapply right_equality;[exact gi|eapply left_equality;[apply successor;exact gj|exact (and_left _ _ _ pair)]].
Qed.
Definition point T w n r i a:=Imp (Le i n)(Imp (dg T w i a)(Le(Add i a) r)).
Lemma point_ren T w n r i a f:rename_formula f(point T w n r i a)=point(rn f T)(rn f w)(rn f n)(rn f r)(rn f i)(rn f a).
Proof. unfold point;cbn [rename_formula rename_term];rewrite ArithmeticBoundedDigitSubstitution.bounded_digit_rename;reflexivity. Qed.
Lemma point_sub T w n r i a f:subst_formula f(point T w n r i a)=point(subst_term f T)(subst_term f w)(subst_term f n)(subst_term f r)(subst_term f i)(subst_term f a).
Proof. unfold point;cbn [subst_formula subst_term];rewrite ArithmeticBoundedDigitSubstitution.bounded_digit_subst;reflexivity. Qed.
Definition level T w n r i:=ArithmeticBoundedQuantifierBlocks.alls 1 (Exp w) (point (up 1 T)(up 1 w)(up 1 n)(up 1 r)(up 1 i)(Var 0)).
Definition property T w n r:=level (shift_term T)(shift_term w)(shift_term n)(shift_term r)(Var 0).
Lemma level_ren T w n r i f:rename_formula f(level T w n r i)=level(rn f T)(rn f w)(rn f n)(rn f r)(rn f i).
Proof. unfold level;rewrite ArithmeticBoundedClauseSyntax.all_block_rename,point_ren,!ArithmeticBoundedClauseSyntax.up_rename;reflexivity. Qed.
Lemma level_sub T w n r i f:subst_formula f(level T w n r i)=level(subst_term f T)(subst_term f w)(subst_term f n)(subst_term f r)(subst_term f i).
Proof. unfold level;rewrite ArithmeticUniversalBlocks.block_subst,point_sub,!ArithmeticGroundHornSyntax.lifted_up;reflexivity. Qed.
Lemma inst_property T w n r i:inst i (property T w n r)=level T w n r i.
Proof. unfold inst,property;rewrite level_sub,!instantiate_shift_term;reflexivity. Qed.
Lemma next_property T w n r:subst_formula next_subst(property T w n r)=level(shift_term T)(shift_term w)(shift_term n)(shift_term r)(Succ(Var 0)).
Proof. unfold property;rewrite level_sub,!ArithmeticOrderDeductions.next_shift;reflexivity. Qed.
Definition use G T w n r i a (L:derives G (level T w n r i))(I:derives G (Le i n))(D:derives G (dg T w i a)):derives G (Le (Add i a) r).
Proof. pose proof (ArithmeticUniversalBlocks.assigned 1 G _ _ (fun _=>a) (fun _ _=>ArithmeticNormalHistoryNodeSyntax.digit_range _ _ _ _ _ D) L) as v.
 rewrite point_sub,!ArithmeticLocalAssignments.assign_up in v;exact (imp_elim _ _ _ (imp_elim _ _ _ v I) D). Qed.
Definition build G T w n r i (go:forall J f a,mv G J f->derives J (Le (rn f i)(rn f n))->derives J (dg (rn f T)(rn f w)(rn f i) a)->derives J (Le(Add (rn f i) a)(rn f r))):derives G (level T w n r i).
Proof. apply ArithmeticBoundedQuantifierBlocks.introduce,imp_intro,imp_intro;apply (go _ (fun i=>1+i)(Var 0));[intros A X;do 2 apply under;apply ArithmeticBoundedQuantifierBlocks.push;exact X|apply under,here|apply here]. Qed.
Definition edges G T w n:=forall J f i a,mv G J f->derives J (Le (Succ i)(rn f n))->derives J (dg (rn f T)(rn f w)(Succ i) a)->
 forall X,(forall K g b,mv J K g->derives K (dg (rn g(rn f T))(rn g(rn f w))(rn g i) b)->link K b (rn g a)->derives K (rename_formula g X))->derives J X.
Theorem length G T w n r a (D:derives G (dg T w Zero r))(E:edges G T w n)(L:derives G (dg T w n a)):
 derives G (Le (Add n a) r).
Proof.
 assert (all:derives G (All(property T w n r))).
 { apply induct;[apply ArithmeticBoundedQuantifierBlocks.alls_bounded;unfold point;repeat first [apply bounded_imp|apply ArithmeticBoundedDigits.digit_bounded|constructor]|rewrite inst_property|rewrite next_property;apply all_intro,imp_intro].
   - apply build;intros J f b m _ d0;pose proof (m _ D) as first;rewrite ArithmeticBoundedDigitSubstitution.bounded_digit_rename in first.
     eapply left_equality;[apply symmetry,ArithmeticAdditionOrder.left_zero|];eapply right_equality;[exact (ArithmeticNormalHistoryTraversal.digit_unique _ _ _ _ _ _ d0 first)|apply reflexive].
   - match goal with |-derives ?C _=>assert (m:mv G C S) by (intros X H;apply under,renaming;exact H) end.
     apply build;intros J f b k range dig;pose (v:=ArithmeticSourceStageSelection.compose _ _ _ _ _ m k).
     eapply (E J (fun i=>f(S i)) (rn f (Var 0)) b v);[rewrite <-(rename_term_comp n f S);exact range|rewrite <-(rename_term_comp T f S),<-(rename_term_comp w f S);exact dig|].
     intros K g b0 mk oldlink edge;pose proof (mk _ (k _ (here (map shift_formula G) (property T w n r)))) as previous;unfold property in previous;rewrite !level_ren in previous.
     rewrite <-(rename_term_comp T f S),<-(rename_term_comp w f S) in oldlink.
     assert (sm:derives K (Le (rn g(rn f(Var 0)))(rn g(rn f(shift_term n))))) by (apply ArithmeticCallBounds.forget_successor;exact (mk _ range)).
     pose proof (use _ _ _ _ _ _ _ previous sm oldlink) as sum.
     cbn [rename_formula rename_term];eapply transitive;[|exact sum].
     eapply left_equality;[apply symmetry,ArithmeticSuccessorDeductions.left_successor|].
     eapply left_equality;[apply arithmetic,addition_successor|apply ArithmeticAdditionOrder.right_monotone;exact (drop _ _ _ edge)]. }
 pose proof (all_elim _ _ n all) as H;rewrite inst_property in H;exact (use _ _ _ _ _ _ _ H (reflexive _ _) L).
Qed.
End ArithmeticGuardedReturnChain.
Print Assumptions ArithmeticGuardedReturnChain.length.
