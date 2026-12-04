(** Compact recovery recurses on the old proof number. Each child may use
    the successor of its parent's visit counter in the same receiving tables. *)
From Stdlib Require Import List Lia.
From PTSrk.SelfConsistency Require Import ArithmeticCheckerProgram ArithmeticFormulaActions ArithmeticClauseFormula
 ArithmeticGroundHornSyntax ArithmeticUniversalBlocks ArithmeticLocalAssignments ArithmeticClauseAssignments
 ArithmeticFusedSymbolicVectorClock ArithmeticBoundedQuantifierBlocks ArithmeticParallelPassObservation.
From ManuscriptPassRounds Require Import RoundLogic.
From ManuscriptOperandWeakening Require Install Conversion.
From ManuscriptProbeTelescope Require TypingInduction WeakState.
From ManuscriptArithmeticTyping Require Import TypingViews GradeInduction.
From ManuscriptCompactPrice Require Budget.
Import ListNotations ElementaryArithmeticSyntax.ElementaryArithmeticSyntax ElementaryArithmetic.ElementaryArithmetic
 ArithmeticCheckerProgram.ArithmeticCheckerProgram ArithmeticCheckerFacts.ArithmeticCheckerFacts
 ArithmeticEquality.ArithmeticEquality ArithmeticLogicalDeductions.ArithmeticLogicalDeductions.
Local Abbreviation rn:=rename_term. Local Abbreviation sub:=WeakState.sub. Local Abbreviation act:=WeakState.act.
Local Abbreviation alls:=ArithmeticBoundedQuantifierBlocks.alls. Local Abbreviation up:=ArithmeticClauseFormula.up.
Local Abbreviation value:=ArithmeticFusedSymbolicVectorClock.value.
Local Abbreviation fields:=TypingInduction.fields_of.
Fixpoint small B xs:=match xs with []=>Eq Zero Zero | x::tl=>And(Le x B)(small B tl) end.
Lemma pack G B xs (data:Install.fit G B xs):derives G(small B xs).
Proof. induction xs as [|x tl IH];[apply eq_reflexivity|apply and_intro;[apply data;left;reflexivity|apply IH;intros y h;apply data;right;exact h]]. Qed.
Lemma unpack G B xs (data:derives G(small B xs)):Install.fit G B xs.
Proof. induction xs as [|x tl IH];[apply Conversion.nil_fit|apply Conversion.cons_fit;[exact(and_left _ _ _ data)|apply IH;exact(and_right _ _ _ data)]]. Qed.
Definition guard(z j:term)(x:env):=And(Le(Add j(x 0))z)(small(Budget.price z j)(fields x)).
Definition point(p x:env) j:=Imp(guard(p 4)j x)(fact(p 8)(Succ(p 7))ArithmeticCheckerProgram.Rule(fields x)).
Definition lift(p:env)i:=up 1(p i).
Definition all(p x:env):=alls 1(p 4)(point(lift p)(lift x)(Var 0)).
Definition schema:=all(fun i=>Var(7+i))Var.
Lemma point_ext p x q y j (P:forall i,p i=q i)(X:forall i,i<7->x i=y i):point p x j=point q y j.
Proof. unfold point,guard,fields;rewrite !P;repeat rewrite X by lia;reflexivity. Qed.
Lemma point_sub p x j s:subst_formula s(point p x j)=point(sub s p)(sub s x)(subst_term s j).
Proof. unfold point,guard,fields;cbn [small subst_formula];rewrite fact_subst;reflexivity. Qed.
Lemma all_sub p x s:subst_formula s(all p x)=all(sub s p)(sub s x).
Proof. unfold all;rewrite ArithmeticUniversalBlocks.block_subst,point_sub;f_equal;apply point_ext;intros;apply ArithmeticGroundHornSyntax.lifted_up. Qed.
Lemma at_fields p x:value 7 schema p x=all p x.
Proof. unfold schema,value;rewrite all_sub;reflexivity. Qed.
Lemma bounded_schema:bounded schema.
Proof. apply ArithmeticBoundedQuantifierBlocks.alls_bounded,bounded_imp;[|apply fact_bounded].
 unfold guard,fields;cbn [small];repeat first[apply bounded_and|apply bounded_le|apply bounded_eq]. Qed.
Theorem use G p x j (I:derives G(all p x))(index:derives G(Le j(p 4)))
 (left:derives G(Le(Add j(x 0))(p 4)))(fit:Install.fit G (Budget.price(p 4)j)(fields x)):
 derives G(fact(p 8)(Succ(p 7))ArithmeticCheckerProgram.Rule(fields x)).
Proof.
 pose proof(ArithmeticUniversalBlocks.assigned 1 G(p 4)_ (fun _=>j)ltac:(intros;exact index)I)as H.
 rewrite point_sub in H.
 assert(same:point(sub(ArithmeticLocalAssignments.assign 1(fun _=>j))(lift p))
  (sub(ArithmeticLocalAssignments.assign 1(fun _=>j))(lift x))j=point p x j).
 { apply point_ext;intros;apply ArithmeticLocalAssignments.assign_up. }
 change(derives G(point(sub(ArithmeticLocalAssignments.assign 1(fun _=>j))(lift p))
  (sub(ArithmeticLocalAssignments.assign 1(fun _=>j))(lift x))j))in H;rewrite same in H.
 exact(imp_elim _ _ _ H(and_intro _ _ _ left(pack _ _ _ fit))).
Qed.
Theorem introduce G p x (local:forall J f,moves G J f->forall j,
 derives J(Le j(rn f(p 4)))->derives J(Le(Add j(rn f(x 0)))(rn f(p 4)))->
 Install.fit J (Budget.price(rn f(p 4))j)(fields(act f x))->
 derives J(fact(rn f(p 8))(Succ(rn f(p 7)))ArithmeticCheckerProgram.Rule(fields(act f x)))):
 derives G(all p x).
Proof.
 apply ArithmeticBoundedQuantifierBlocks.introduce,imp_intro.
 refine(local _ (fun i=>1+i) _ (Var 0) _ _ _).
 - intros A d;apply under,ArithmeticBoundedQuantifierBlocks.push,d.
 - apply under,ArithmeticClauseAssignments.variable_bound;cbn;lia.
 - exact(and_left _ _ _(here _ _)).
 - apply unpack;exact(and_right _ _ _(here _ _)).
Qed.
Print Assumptions use.
