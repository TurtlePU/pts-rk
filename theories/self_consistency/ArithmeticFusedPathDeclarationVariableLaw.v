(** The two prices of a selected variable of product type under a typed
    prefix come from the captured declaration at that cutoff. This bounded
    formula only refers to the original assigned mark. *)
From Stdlib Require Import Lists.List Lia.
From PTSrk.SelfConsistency Require Import StructuralCodes ElementaryArithmeticSyntax ElementaryArithmetic ArithmeticEquality ArithmeticLogicalDeductions ArithmeticOrderDeductions
 ArithmeticFormulaActions ArithmeticClauseFormula ArithmeticClauseRenaming ArithmeticQuantifierBlocks ArithmeticBoundedQuantifierBlocks ArithmeticBoundedClauseSyntax
 ArithmeticGroundHornSyntax ArithmeticLocalAssignments ArithmeticUniversalBlocks ArithmeticSelectedStampWitness ArithmeticSelectedStampLeaves
 ArithmeticFusedSelectedTypedMark ArithmeticFusedSelectedTypedMarkRules ArithmeticTypedOffsetPrefix ArithmeticRankedLookupInterfaces ArithmeticWorkerBodyLabelledLambda
 ArithmeticCheckerProgram ArithmeticCheckerFacts ArithmeticTypedEnvironmentSyntax ArithmeticSelectedLambdaComparison ArithmeticFusedOccurrenceCopyHead ArithmeticFusedOccurrenceCopyInterface
 ArithmeticBinaryConstructors ArithmeticArgumentPruning ArithmeticFusedPathDeclarationSelectedCall ArithmeticFusedPathDeclarationProductReceipt ArithmeticFusedSelectedPathLambda
 ArithmeticFactTransport ArithmeticRankStampNodes ArithmeticRankStampChildren ArithmeticDigitBounds ArithmeticCallBounds ArithmeticPairDeductions ArithmeticRankStampWitness ArithmeticSourceModelWitnesses
 ArithmeticHereditaryNormalSetup ArithmeticSuperdevelopmentSubstitutionInduction ArithmeticDiscreteOrder ArithmeticFusedOccurrenceCopySweepCode.
Module ArithmeticFusedPathDeclarationVariableLaw.
Import ListNotations StructuralCodes ElementaryArithmeticSyntax.ElementaryArithmeticSyntax ElementaryArithmetic.ElementaryArithmetic ArithmeticEquality.ArithmeticEquality
 ArithmeticLogicalDeductions.ArithmeticLogicalDeductions ArithmeticOrderDeductions.ArithmeticOrderDeductions ArithmeticCheckerProgram.ArithmeticCheckerProgram
 ArithmeticSelectedStampWitness.ArithmeticSelectedStampWitness.
Local Abbreviation fs:=(nat->term). Local Abbreviation rn:=rename_term. Local Abbreviation st:=subst_term.
Local Abbreviation rr:=ArithmeticSuperdevelopmentSubstitutionInduction.ren. Local Abbreviation ss:=ArithmeticSuperdevelopmentSubstitutionInduction.sub.
Local Abbreviation ready:=ArithmeticSelectedStampLeaves.ready. Local Abbreviation pre:=ArithmeticTypedOffsetPrefix.state. Local Abbreviation grades:=ArithmeticRankedLookupInterfaces.grades.
Local Abbreviation ty:=ArithmeticTypedEnvironmentSyntax.typing. Local Abbreviation num:=ArithmeticWorkerBodyLabelledLambda.number.
Local Abbreviation src:=ArithmeticSelectedLambdaComparison.source. Local Abbreviation read0:=ArithmeticFusedOccurrenceCopyInterface.reading.
Local Abbreviation shape:=ArithmeticFusedOccurrenceCopyHead.shape. Local Abbreviation var:=(unary TVar). Local Abbreviation pi:=(binary TPi).
Local Abbreviation width:=ArithmeticFusedSelectedTypedMark.width. Local Abbreviation receipt:=ArithmeticFusedPathDeclarationProductReceipt.receipt.
Definition input X(w s:fs):=And(Eq(s 0)(Add(w 0)(s 2)))(And(pre(prefixes X)(w 0)(w 1)(s 2)(s 1))
 (And(ty(obs X)(s 0)(s 1)(var(s 3))(pi(s 4)(s 5)))(And(num(obs X)(s 3)(Add(w 4)(s 2)))(grades(obs X)(s 0)(s 1)(s 4)(s 5)(s 6)(s 7)(s 8)(s 9))))).
Definition point X(w s:fs):=Imp(input X w s)(Imp(shape true(w 5))(read0(src X)(w 3)(w 5)(w 6)(s 7)(s 9))).
Definition law X(w:fs):=ArithmeticBoundedQuantifierBlocks.alls 10(width X)(point(lift 10 X)(rr(fun i=>10+i)w)Var).
Lemma point_ren X w s f:rename_formula f(point X w s)=point(ren f X)(rr f w)(rr f s).
Proof. unfold point,input;cbn[rename_formula];rewrite ArithmeticTypedOffsetPrefix.state_rename,ArithmeticTypedEnvironmentSyntax.typing_rename,
 ArithmeticArgumentPruning.unary_rename,ArithmeticBinaryConstructors.binary_rename,ArithmeticWorkerBodyLabelledLambda.number_rename,ArithmeticRankedLookupInterfaces.grades_ren,
 ArithmeticFusedOccurrenceCopyHead.shape_ren,ArithmeticFusedOccurrenceCopyInterface.reading_ren;reflexivity. Qed.
Lemma point_sub X w s f:subst_formula f(point X w s)=point(sub f X)(ss f w)(ss f s).
Proof. unfold point,input,grades,ArithmeticWorkerBodyLabelledLambda.sorted,num;cbn[subst_formula];rewrite ArithmeticTypedOffsetPrefix.state_subst,!ArithmeticTypedEnvironmentSyntax.typing_subst,
 !ArithmeticCheckerFacts.fact_subst,ArithmeticFusedOccurrenceCopyHead.shape_sub,ArithmeticFusedOccurrenceCopyInterface.reading_sub;reflexivity. Qed.
Lemma point_ext X (w v s t:fs)(W:forall j,j<>14->w j=v j)(S:forall j,j<10->s j=t j):point X w s=point X v t.
Proof. unfold point,input;repeat rewrite W by discriminate;repeat rewrite S by lia;reflexivity. Qed.
Lemma law_ext X w v(W:forall j,j<>14->w j=v j):law X w=law X v.
Proof. unfold law;f_equal;apply point_ext;[intros j hj;unfold rr;rewrite W by exact hj;reflexivity|reflexivity]. Qed.
Lemma law_ren X w f:rename_formula f(law X w)=law(ren f X)(rr f w).
Proof. unfold law;rewrite ArithmeticBoundedClauseSyntax.all_block_rename,point_ren,ren_lift;f_equal;apply point_ext;
 [intros j _;apply ArithmeticBoundedClauseSyntax.up_rename|intros j h;unfold rr;cbn[rename_term];f_equal;apply ArithmeticClauseRenaming.lift_many_before;exact h]. Qed.
Lemma law_sub X w f:subst_formula f(law X w)=law(sub f X)(ss f w).
Proof. unfold law;rewrite ArithmeticUniversalBlocks.block_subst,point_sub,sub_lift;f_equal;apply point_ext;
 [intros j _;apply ArithmeticGroundHornSyntax.lifted_up|intros j h;apply ArithmeticGroundHornSyntax.lifts_before;exact h]. Qed.
Lemma law_bounded X w:bounded(law X w).
Proof. apply ArithmeticBoundedQuantifierBlocks.alls_bounded;unfold point,input,grades,ArithmeticWorkerBodyLabelledLambda.sorted;repeat first[
 apply ArithmeticBoundedQuantifierBlocks.exists_bounded|apply ArithmeticFusedOccurrenceCopyInterface.reading_bounded|apply ArithmeticTypedOffsetPrefix.state_bounded|
 apply ArithmeticCheckerFacts.fact_bounded|constructor]. Qed.
Local Ltac parts H:=first[exact H|exact(and_left _ _ _ H)|let z:=constr:(and_right _ _ _ H)in parts z].
Local Ltac eqs:=repeat first[split|exact tt|apply eq_reflexivity|assumption].
Local Ltac take m h law0:=let e:=fresh in pose proof(m _ h)as e;rewrite law0 in e;exact e.
Definition at_input G X w s D A B g a i b j (M:derives G(ready X))(start:derives G(Eq(w 0)(Succ(w 3))))
 (root:derives G(receipt(obs X)(w 3)(w 4)(w 1)D A B g))(paid:derives G(grades(obs X)(w 3)D A B a i b j))(old:derives G(read0(src X)(w 3)(w 5)(w 6)i j))
 (local:derives G(input X w s)):derives G(read0(src X)(w 3)(w 5)(w 6)(s 7)(s 9)).
Proof.
 pose(pre0:=and_left _ _ _ (and_right _ _ _ local)). pose(inc:=addition_left _ _ _ (s 2) start).
 assert(prefix:derives G(pre(prefixes X)(Succ(w 3))(w 1)(s 2)(s 1))).
 {apply and_intro;[eapply ArithmeticFactTransport.transport;[|exact(and_left _ _ _ pre0)];eqs|apply and_intro;[exact(and_left _ _ _ (and_right _ _ _ pre0))|apply and_intro;[|exact(and_right _ _ _ (and_right _ _ _ (and_right _ _ _ pre0)))]]].
  eapply ArithmeticFactTransport.transport;[|exact(and_left _ _ _ (and_right _ _ _ (and_right _ _ _ pre0)))];eqs. }
 pose(gr:=ArithmeticFusedPathDeclarationSelectedCall.variable G X(w 3)(w 4)(w 1)D A B g(s 2)(s 0)(s 1)(s 3)(s 4)(s 5)(s 6)(s 7)(s 8)(s 9)M root prefix
 (transitivity _ _ _ _ (symmetry _ _ _ inc)(symmetry _ _ _ (and_left _ _ _ local)))ltac:(parts local)ltac:(parts local)ltac:(parts local)).
 pose(eq:=ArithmeticRankedLookupInterfaces.compare _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ (and_left _ _ _ M)paid gr(eq_reflexivity _ _)).
 exact(ArithmeticFusedSelectedPathLambda.grades _ _ _ _ _ _ _ _ _ old(and_left _ _ _ eq)(and_right _ _ _ eq)).
Qed.
Theorem lambda G X (w:fs) D A B g a i b j (M:derives G(ready X))(start:derives G(Eq(w 0)(Succ(w 3))))
 (root:derives G(receipt(obs X)(w 3)(w 4)(w 1)D A B g))(paid:derives G(grades(obs X)(w 3)D A B a i b j))(old:derives G(read0(src X)(w 3)(w 5)(w 6)i j)):derives G(law X w).
Proof.
 apply ArithmeticBoundedQuantifierBlocks.introduce;unfold point;apply imp_intro,imp_intro.
 pose(f:=fun i=>10+i). match goal with |- derives (?h::?l::?K) _=>pose(m:=fun C (pr:derives G C)=>under _ h _ (ArithmeticSourceModelWitnesses.under_block 10 G(width X) l C pr)) end.
 eapply(at_input _ (ren f X)(rr f w)Var(rn f D)(rn f A)(rn f B)(rn f g)(rn f a)(rn f i)(rn f b)(rn f j));
 first[take m M ArithmeticSelectedStampLeaves.ready_ren|exact(m _ start)|take m root ArithmeticFusedPathDeclarationProductReceipt.receipt_ren|
 take m paid ArithmeticRankedLookupInterfaces.grades_ren|take m old ArithmeticFusedOccurrenceCopyInterface.reading_ren|apply under,here].
Qed.
Theorem neutral G X (w:fs)(rigid:derives G(Not(shape true(w 5)))):derives G(law X w).
Proof. apply ArithmeticBoundedQuantifierBlocks.introduce;unfold point;apply imp_intro,imp_intro;apply false_elim.
 match goal with |-derives (?h::?l::?K) _=>pose proof(ArithmeticSourceModelWitnesses.under_block 10 G(width X) l _ rigid)as neg end.
 unfold ArithmeticQuantifierBlocks.raise,Not in neg;cbn[rename_formula]in neg;rewrite ArithmeticFusedOccurrenceCopyHead.shape_ren in neg.
 eapply imp_elim;[apply under;exact neg|apply here]. Qed.
Theorem apply_at G X w s (paid:derives G(law X w))(local:derives G(input X w s))(head:derives G(shape true(w 5))):
 derives G(read0(src X)(w 3)(w 5)(w 6)(s 7)(s 9)).
Proof.
 pose(T:=and_left _ _ _ (and_right _ _ _ (and_right _ _ _ local))).
 pose(N:=and_left _ _ _ (and_right _ _ _ (and_right _ _ _ (and_right _ _ _ local)))).
 pose(g:=and_right _ _ _ (and_right _ _ _ (and_right _ _ _ (and_right _ _ _ local)))). pose(ga:=and_left _ _ _ g). pose(gb:=and_right _ _ _ g).
 pose(used:=ArithmeticFusedSelectedTypedMarkRules.typed G X _ _ _ _ 0 T).
 assert(bnd:forall j,j<10->derives G(Le(s j)(width X))).
 { intros j hj;do 10(destruct j as [|j];[first[exact used|exact(ArithmeticFusedSelectedTypedMarkRules.typed _ _ _ _ _ _ 1 T)|
     exact(ArithmeticFusedSelectedTypedMarkRules.typed _ _ _ _ _ _ 2(and_left _ _ _ ga))|exact(ArithmeticFusedSelectedTypedMarkRules.typed _ _ _ _ _ _ 2(and_left _ _ _ gb))|
     solve[apply ArithmeticRankStampNodes.capacity;first[exact(ArithmeticRankStampChildren.num_width _ _ _ _ 0 N)|exact(ArithmeticRankStampChildren.num_width _ _ _ _ 0(and_right _ _ _ ga))|
     exact(ArithmeticRankStampChildren.num_width _ _ _ _ 1(and_right _ _ _ ga))|exact(ArithmeticRankStampChildren.num_width _ _ _ _ 0(and_right _ _ _ gb))|
     exact(ArithmeticRankStampChildren.num_width _ _ _ _ 1(and_right _ _ _ gb))]]|
     eapply transitive;[eapply ArithmeticOrderDeductions.right_equality;[apply symmetry;exact(and_left _ _ _ local)|apply ArithmeticDigitBounds.extend_left]|exact used]]|]);lia. }
 pose proof(ArithmeticUniversalBlocks.assigned 10 G(width X)_ s bnd paid)as line;rewrite point_sub,assign_lift in line.
 assert(E:point X(ss(ArithmeticLocalAssignments.assign 10 s)(rr(fun i=>10+i)w))(ss(ArithmeticLocalAssignments.assign 10 s)Var)=point X w s).
 {apply point_ext;[intros j _;apply ArithmeticLocalAssignments.assign_up|intros j hj;apply ArithmeticLocalAssignments.assign_before;exact hj]. }
 rewrite E in line;exact(imp_elim _ _ _ (imp_elim _ _ _ line local)head).
Qed.
End ArithmeticFusedPathDeclarationVariableLaw.
Print Assumptions ArithmeticFusedPathDeclarationVariableLaw.lambda.
