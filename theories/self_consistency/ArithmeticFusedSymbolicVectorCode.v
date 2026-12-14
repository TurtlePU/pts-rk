(** Bounded comprehension on a single vertex code can express arbitrary
    bounded predicates of its finite coordinates. Injectivity of the
    literal tuple encoding recovers the same predicate at the named fields. *)
From Stdlib Require Import Lists.List Arith.PeanoNat Lia.
From PTSrk.SelfConsistency Require Import ElementaryArithmeticSyntax ElementaryArithmetic ArithmeticEquality ArithmeticLogicalDeductions ArithmeticFormulaActions
 ArithmeticDigitSubstitution ArithmeticFusedSymbolicVectorClock ArithmeticFusedSymbolicVectorEquality ArithmeticParallelPassObservation ArithmeticClauseFormula ArithmeticCallSyntax
 ArithmeticTreeCodes ArithmeticCheckerProgram ArithmeticSuccessorDeductions ArithmeticFiniteSets ArithmeticCallArguments ArithmeticBoundedQuantifierBlocks ArithmeticBoundedClauseSyntax ArithmeticGroundHornSyntax ArithmeticLocalAssignments
 ArithmeticWitnessAssignments ArithmeticQuantifierBlocks ArithmeticUniversalBlocks ArithmeticFiniteSetActions ArithmeticClauseRenaming.
Module ArithmeticFusedSymbolicVectorCode.
Import ListNotations ElementaryArithmeticSyntax.ElementaryArithmeticSyntax ElementaryArithmetic.ElementaryArithmetic ArithmeticEquality.ArithmeticEquality
 ArithmeticLogicalDeductions.ArithmeticLogicalDeductions ArithmeticClauseFormula.ArithmeticClauseFormula.
Local Abbreviation rn:=rename_term. Local Abbreviation ren:=ArithmeticParallelPassObservation.ren. Local Abbreviation sub:=ArithmeticParallelPassObservation.sub.
Local Abbreviation value:=ArithmeticFusedSymbolicVectorClock.value.
Fixpoint fields k (s:nat->term):=match k with 0=>[]|S j=>s 0::fields j (fun i=>s(S i)) end.
Lemma fields_nth k s i (h:i<k):nth i (fields k s) Zero=s i.
Proof. revert s i h;induction k;intros s [|i] h;try lia;[reflexivity|cbn [fields nth];exact (IHk (fun z=>s(S z)) i ltac:(lia))]. Qed.
Lemma fields_map k (f:term->term) s:map f(fields k s)=fields k (fun i=>f(s i)).
Proof. revert s;induction k;intro s;cbn [fields map];[reflexivity|rewrite IHk;reflexivity]. Qed.
Lemma fields_ext k s v (e:forall i,i<k->s i=v i):fields k s=fields k v.
Proof. revert s v e;induction k;intros;[reflexivity|cbn [fields];f_equal;[apply e;lia|apply IHk;intros;apply e;lia]]. Qed.
Definition code k s:=ArithmeticCheckerProgram.tuple_term (fields k s).
Lemma code_ren k s f:rn f (code k s)=code k (ren f s).
Proof. unfold code;rewrite ArithmeticCallSyntax.tuple_rename,fields_map;reflexivity. Qed.
Lemma code_sub k s f:subst_term f (code k s)=code k (sub f s).
Proof. unfold code;rewrite ArithmeticCallSyntax.tuple_subst,fields_map;reflexivity. Qed.
Lemma code_ext k s v (e:forall i,i<k->s i=v i):code k s=code k v.
Proof. unfold code;rewrite (fields_ext k s v e);reflexivity. Qed.
Definition argument G k s v (e:derives G (Eq (code k s)(code k v)))i(h:i<k):derives G (Eq(s i)(v i)).
Proof. pose proof (ArithmeticCallArguments.tuple_argument (fields k s)(fields k v) G i e) as out;rewrite !fields_nth in out by exact h;exact out. Defined.
Definition test k B A p x:=ArithmeticBoundedQuantifierBlocks.exists_block k B (And (Eq(up k x)(code k Var))(value k A (ren (fun i=>k+i)p)Var)).
Definition predicate k B A p:=test k (shift_term B) A (ren S p)(Var 0).
Lemma test_ren k B A p x f:rename_formula f (test k B A p x)=test k (rn f B)A(ren f p)(rn f x).
Proof. unfold test;rewrite ArithmeticBoundedClauseSyntax.block_rename;cbn [rename_formula];rewrite ArithmeticBoundedClauseSyntax.up_rename,code_ren,ArithmeticFusedSymbolicVectorClock.value_ren.
 f_equal;f_equal.
 - f_equal;apply code_ext;intros i h;unfold ren;cbn [rename_term];f_equal;apply ArithmeticClauseRenaming.lift_many_before;exact h.
 - apply ArithmeticFusedSymbolicVectorClock.value_ext;[intro i;apply ArithmeticBoundedClauseSyntax.up_rename|intros i h;unfold ren;cbn [rename_term];f_equal;apply ArithmeticClauseRenaming.lift_many_before;exact h].
Qed.
Lemma test_sub k B A p x f:subst_formula f (test k B A p x)=test k (subst_term f B)A(sub f p)(subst_term f x).
Proof. unfold test;rewrite ArithmeticGroundHornSyntax.block_subst;cbn [subst_formula];rewrite ArithmeticGroundHornSyntax.lifted_up,code_sub,ArithmeticFusedSymbolicVectorClock.value_sub.
 f_equal;f_equal.
 - f_equal;apply code_ext;intros i h;apply ArithmeticGroundHornSyntax.lifts_before;exact h.
 - apply ArithmeticFusedSymbolicVectorClock.value_ext;[intro i;apply ArithmeticGroundHornSyntax.lifted_up|intros i h;apply ArithmeticGroundHornSyntax.lifts_before;exact h].
Qed.
Lemma test_ext k B A p q x (e:forall i,p i=q i):test k B A p x=test k B A q x.
Proof. unfold test;f_equal;f_equal;apply ArithmeticFusedSymbolicVectorClock.value_ext;[intro i;unfold ren;rewrite e;reflexivity|reflexivity]. Qed.
Lemma inst_pred k B A p x:inst x(predicate k B A p)=test k B A p x.
Proof. unfold predicate,inst;rewrite test_sub,ArithmeticEquality.instantiate_shift_term;apply test_ext;intro i;apply ArithmeticEquality.instantiate_shift_term. Qed.
Lemma ren_pred k B A p f:rename_formula(lift_rename f)(predicate k B A p)=predicate k (rn f B) A (ren f p).
Proof. unfold predicate;rewrite test_ren,ArithmeticFormulaActions.rename_shift;apply test_ext;intro i;apply ArithmeticFormulaActions.rename_shift. Qed.
Lemma bounded_test k B A p x (b:bounded A):bounded (test k B A p x).
Proof. unfold test;apply ArithmeticBoundedQuantifierBlocks.exists_bounded,bounded_and;[constructor|apply ArithmeticFiniteSetActions.substitution_bounded,b]. Qed.
Definition pack G k B A p s (paid:forall i,i<k->derives G (Le(s i)B))(ok:derives G (value k A p s)):derives G (test k B A p(code k s)).
Proof. unfold test;eapply (ArithmeticWitnessAssignments.witnesses G k _ _ s);[exact paid|]. cbn [subst_formula];rewrite ArithmeticLocalAssignments.assign_up,code_sub,ArithmeticFusedSymbolicVectorClock.value_sub.
 apply and_intro;[erewrite code_ext;[apply eq_reflexivity|intros i h;symmetry;apply ArithmeticLocalAssignments.assign_before;exact h]|].
 erewrite ArithmeticFusedSymbolicVectorClock.value_ext;[exact ok|intro i;apply ArithmeticLocalAssignments.assign_up|intros i h;apply ArithmeticLocalAssignments.assign_before;exact h]. Qed.
Definition unpack G k B A p s (stored:derives G (test k B A p(code k s))):derives G (value k A p s).
Proof.
 eapply ArithmeticBoundedQuantifierBlocks.eliminate;[|exact stored];unfold ArithmeticQuantifierBlocks.raise;rewrite ArithmeticFusedSymbolicVectorClock.value_ren.
 match goal with |-derives (?H::?J) _=>pose (C:=H::J);pose (at0:=here J H) end.
 eapply ArithmeticFusedSymbolicVectorEquality.transport;[|exact (and_right _ _ _ at0)].
 intros i h. pose (f:=fun z=>k+z). assert (edges:derives C (Eq (code k(ren f s))(code k Var))).
 { change (code k (ren f s)) with (code k (ren (fun z=>k+z)s));rewrite <-code_ren;exact (and_left _ _ _ at0). }
 apply symmetry;exact (argument _ k _ _ edges i h).
Qed.
Definition get G k B A p table lim s (model:derives G (ArithmeticFiniteSets.realizes (predicate k B A p)table (Succ lim)))
 (cap:derives G (Le (code k s)lim))(mem:derives G (ArithmeticFiniteComprehension.ArithmeticFiniteComprehension.member table (code k s))):derives G (value k A p s).
Proof. eapply unpack;rewrite <-inst_pred;eapply forward;[eapply ArithmeticFiniteSetActions.use_member;[exact model|apply ArithmeticSuccessorDeductions.successor_monotone;exact cap]|exact mem]. Defined.
Definition put G k B A p table lim s (model:derives G (ArithmeticFiniteSets.realizes (predicate k B A p)table (Succ lim)))
 (cap:derives G (Le (code k s)lim))(paid:forall i,i<k->derives G (Le(s i) B))(h:derives G (value k A p s)):
 derives G (ArithmeticFiniteComprehension.ArithmeticFiniteComprehension.member table (code k s)).
Proof. eapply backward;[eapply ArithmeticFiniteSetActions.use_member;[exact model|apply ArithmeticSuccessorDeductions.successor_monotone;exact cap]|rewrite inst_pred;eapply pack;eassumption]. Defined.
End ArithmeticFusedSymbolicVectorCode.
Print Assumptions ArithmeticFusedSymbolicVectorCode.unpack.
