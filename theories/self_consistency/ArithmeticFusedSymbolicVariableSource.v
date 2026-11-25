(** Open the actual raw-substitution clause at a variable, at any cutoff.
    The typing lookup is for that same physical variable and classifier.
    In the above-cutoff case the predecessor name comes directly from
    the chosen substitution clause. *)
From Stdlib Require Import Lists.List Lia.
From PTSrk.SelfConsistency Require Import StructuralCodes ElementaryArithmeticSyntax ElementaryArithmetic ArithmeticEquality ArithmeticLogicalDeductions ArithmeticOrderDeductions
 ArithmeticCheckerProgram ArithmeticCheckerFacts ArithmeticNormalizedProgram ArithmeticHereditaryNormalSetup ArithmeticTypedEnvironmentSyntax ArithmeticTypedSourcePackets
 ArithmeticCapturedBinderRows ArithmeticSubstitutionVariableCases ArithmeticSubstitutionVariableGuards ArithmeticConstructorInversion ArithmeticHornCases ArithmeticCallCongruence ArithmeticClauseArguments ArithmeticClauseFormula
 ArithmeticQuantifierBlocks ArithmeticSourceModelWitnesses ArithmeticArgumentPruning ArithmeticTreeDeductions ArithmeticFactTransport ArithmeticSelectedVariableClassifier ArithmeticRigidReadback.
Module ArithmeticFusedSymbolicVariableSource.
Import ListNotations StructuralCodes ElementaryArithmeticSyntax.ElementaryArithmeticSyntax ElementaryArithmetic.ElementaryArithmetic ArithmeticEquality.ArithmeticEquality
 ArithmeticLogicalDeductions.ArithmeticLogicalDeductions ArithmeticOrderDeductions.ArithmeticOrderDeductions ArithmeticCheckerProgram.ArithmeticCheckerProgram
 ArithmeticCheckerFacts.ArithmeticCheckerFacts ArithmeticHereditaryNormalSetup.ArithmeticHereditaryNormalSetup ArithmeticClauseFormula.ArithmeticClauseFormula ArithmeticSubstitutionVariableCases.ArithmeticSubstitutionVariableCases.
Local Abbreviation rn:=rename_term. Local Abbreviation mv:=ArithmeticSourceModelWitnesses.extends. Local Abbreviation raw Q op xs:=(fact (syntax_table Q)(Succ(syntax_bound Q))op xs).
Local Abbreviation var:=(unary TVar). Local Abbreviation num:=ArithmeticTypedSourcePackets.nat_value. Local Abbreviation read:=ArithmeticTypedSourcePackets.read.
Local Abbreviation row:=ArithmeticCapturedBinderRows.row. Local Abbreviation ty:=ArithmeticTypedEnvironmentSyntax.typing.
Local Ltac eqs:=repeat first [split|exact tt|apply eq_reflexivity|assumption].
Definition index q i k:=match q with Below=>i|Selected=>k|Above=>Succ i end.
Definition facts q Q n C k U a T x h z i b:=And (num Q a (index q i k))
 (And (Le (Succ(index q i k))(Succ n))(And (raw Q Lookup [C;index q i k;T])
 (match q with Below=>And (Le (Succ i)k)(And (Eq x(var a))(Eq (var a) z))
 |Selected=>And (Eq x U)(read Q n U h z)
 |Above=>And (num Q b i)(And (Le k i)(And (Eq x(var b))(Eq (var b)z))) end))).
Definition accepts G Q n C k U a T x h z X:=forall J f q i b,mv G J f->derives J (facts q (rename_parameters f Q)(rn f n)(rn f C)(rn f k)(rn f U)(rn f a)(rn f T)
 (rn f x)(rn f h)(rn f z)i b)->derives J (rename_formula f X).
Definition branch q G Q n C k U a T x h z X (mq:derives G (conditions Q))(typed:derives G (ty Q (Succ n) C (var a)T))(rr:derives G (read Q n x h z))
 (use:accepts G Q n C k U a T x h z X):ArithmeticHornCases.branch (clause q) G (syntax_bound Q)(syntax_table Q)(Succ(syntax_bound Q))(invoke Substitute [k;U;var a;x])X.
Proof.
 unfold ArithmeticHornCases.branch,ArithmeticQuantifierBlocks.raise.
 pose (len:=local_count(clause q)). pose (f:=fun i=>len+i). pose (P:=rename_parameters f Q).
 match goal with |- derives (?v::?ctx) _=>pose (J:=v::ctx);pose (m:=ArithmeticSourceModelWitnesses.under_block len G (syntax_bound Q)v);pose (mx:=here ctx v) end.
 pose (arg:=ArithmeticClauseArguments.argument J (clause q)(syntax_table Q)(Succ(syntax_bound Q)) Substitute
 [Var 0;Var 1;var(Var 2);output q][k;U;var a;x]).
 pose (cut:=arg 0 (head_exact q) mx). pose (operand:=arg 1 (head_exact q) mx).
 pose proof (arg 2 (head_exact q) mx) as lit;cbn [nth] in lit;unfold ArithmeticClauseFormula.up in lit;rewrite ArithmeticArgumentPruning.unary_rename in lit.
 pose (name:=ArithmeticTreeDeductions.unary_injective _ _ _ _ lit).
 pose (at0:=output_equation J q (syntax_table Q)(Succ(syntax_bound Q))k U a x mx).
 pose (input:=input_fact J q (syntax_table Q)(Succ(syntax_bound Q))_ mx).
 assert (nv:derives J (num P (rn f a)(number q))) by (eapply ArithmeticFactTransport.transport;[|exact input];eqs).
 pose proof (m _ typed) as src;rewrite ArithmeticTypedEnvironmentSyntax.typing_rename,ArithmeticArgumentPruning.unary_rename in src.
 pose proof (m _ mq) as mm;rewrite conditions_rename in mm. pose proof (m _ rr) as rd;unfold read in rd;rewrite ArithmeticNormalizedFacts.ArithmeticNormalizedFacts.fact_rename in rd.
 pose (lookup:=ArithmeticSelectedVariableClassifier.at_index J P (Succ(rn f n))(rn f C)(rn f a)(number q)(rn f T)mm nv src).
 pose (tests0:=ArithmeticClauseArguments.tests J (clause q)(syntax_table Q)(Succ(syntax_bound Q))(invoke Substitute [k;U;var a;x])mx).
 destruct q.
 - eapply (use J f Below (Var 3)Zero m);apply and_intro;[exact nv|apply and_intro;[exact (and_left _ _ _ lookup)|apply and_intro;[exact (and_right _ _ _ lookup)|]]].
   apply and_intro;[eapply right_equality;[exact cut|exact (and_left _ _ _ tests0)]|].
   assert (e:derives J (Eq (rn f x)(var(rn f a)))) by (eapply transitivity;[apply symmetry;exact at0|unfold var,unary;apply ArithmeticCallCongruence.pair_equal;[apply eq_reflexivity|exact name]]).
   apply and_intro;[exact e|eapply (ArithmeticRigidReadback.leaf J true);[exact (normal_model _ _ mm)|eapply ArithmeticFactTransport.transport;[|exact rd];eqs]].
 - eapply (use J f Selected Zero Zero m).
   assert (nk:derives J (num P (rn f a)(rn f k))) by (eapply ArithmeticFactTransport.transport;[|exact nv];eqs).
   pose (lk:=ArithmeticSelectedVariableClassifier.at_index J P (Succ(rn f n))(rn f C)(rn f a)(rn f k)(rn f T)mm nk src).
   assert (e:derives J (Eq (rn f x)(rn f U))) by (eapply transitivity;[apply symmetry;exact at0|exact operand]).
   apply and_intro;[exact nk|apply and_intro;[exact (and_left _ _ _ lk)|apply and_intro;[exact (and_right _ _ _ lk)|apply and_intro;[exact e|eapply ArithmeticFactTransport.transport;[|exact rd];eqs]]]].
 - eapply (use J f Above (Var 4)(Var 3)m);apply and_intro;[exact nv|apply and_intro;[exact (and_left _ _ _ lookup)|apply and_intro;[exact (and_right _ _ _ lookup)|]]].
   pose (pred:=ArithmeticClauseArguments.premise J subst_above (syntax_table Q)(Succ(syntax_bound Q))(invoke Substitute [k;U;var a;x])2 Natural [Var 3;Var 4] ltac:(cbn;lia) eq_refl mx).
   pose (e:=symmetry _ _ _ at0).
   apply and_intro;[exact pred|apply and_intro;[eapply left_equality;[exact cut|exact (and_left _ _ _ tests0)]|apply and_intro;[exact e|]]].
   eapply (ArithmeticRigidReadback.leaf J true);[exact (normal_model _ _ mm)|eapply ArithmeticFactTransport.transport;[|exact rd];eqs].
Qed.
Definition select G Q n C k U t a T x h z X (mq:derives G (conditions Q))(typed:derives G (ty Q (Succ n)C t T))(op:derives G (row Q n k U t x h z))
 (shape:derives G (Eq t(var a)))(use:accepts G Q n C k U a T x h z X):derives G X.
Proof.
 assert (vt:derives G (ty Q (Succ n)C(var a)T)) by (eapply ArithmeticFactTransport.transport;[|exact typed];eqs).
 assert (raw0:derives G (raw Q Substitute [k;U;var a;x])) by (eapply ArithmeticFactTransport.transport;[|exact (and_left _ _ _ op)];eqs).
 eapply ArithmeticHornCases.run;[|exact (ArithmeticConstructorInversion.substitution_invert G TVar _ _ _ k U a x (original_model _ _ mq)raw0)].
 split;[exact (branch Below _ _ _ _ _ _ _ _ _ _ _ _ mq vt (and_right _ _ _ op) use)|split;[exact (branch Selected _ _ _ _ _ _ _ _ _ _ _ _ mq vt (and_right _ _ _ op) use)|
 split;[exact (branch Above _ _ _ _ _ _ _ _ _ _ _ _ mq vt (and_right _ _ _ op) use)|exact tt]]].
Qed.
End ArithmeticFusedSymbolicVariableSource.
Print Assumptions ArithmeticFusedSymbolicVariableSource.select.
