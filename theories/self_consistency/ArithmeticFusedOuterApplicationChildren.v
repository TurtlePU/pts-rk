(** Earlier typing rows of the outer application. The assignment is the fifteen
    variables of the original clause. Each child can spend the horizon and
    grade budget of the strict row on its own physical frame. *)
From Stdlib Require Import Lists.List.
From PTSrk.SelfConsistency Require Import StructuralCodes ElementaryArithmeticSyntax ElementaryArithmetic
 ArithmeticLogicalDeductions ArithmeticOrderDeductions ArithmeticAdditionOrder ArithmeticMultiplicationOrder
 ArithmeticCheckerProgram ArithmeticCheckerFacts ArithmeticNormalizedProgram ArithmeticNormalizedFacts
 ArithmeticHereditaryNormalSetup ArithmeticTypedEnvironmentSyntax ArithmeticArgumentPruning ArithmeticBinaryConstructors
 ArithmeticTypingRowDescent ArithmeticFusedSourceRange ArithmeticFusedFutureFamilyInstance ArithmeticFusedFutureFrameEntries
 ArithmeticFusedFutureFamilySetup ArithmeticFusedFutureFrameFamily ArithmeticFusedFutureBinderFamily
 ArithmeticFusedFutureApplicationInputs ArithmeticFusedFramedFunding ArithmeticFusedMemorySource
 ArithmeticFusedIndexedMemoryFamily ArithmeticFusedStagedSource ArithmeticFusedStagedDispatch ArithmeticFusedOuterGrade
 ArithmeticFusedOuterBinderInputs ArithmeticFusedPathBudget ArithmeticFusedIndexedProductClause ArithmeticFusedZeroFrameWitnesses.
Module ArithmeticFusedOuterApplicationChildren.
Import ListNotations StructuralCodes ElementaryArithmeticSyntax.ElementaryArithmeticSyntax ElementaryArithmetic.ElementaryArithmetic
 ArithmeticLogicalDeductions.ArithmeticLogicalDeductions ArithmeticOrderDeductions.ArithmeticOrderDeductions
 ArithmeticCheckerProgram.ArithmeticCheckerProgram ArithmeticCheckerFacts.ArithmeticCheckerFacts
 ArithmeticNormalizedProgram.ArithmeticNormalizedProgram ArithmeticHereditaryNormalSetup.ArithmeticHereditaryNormalSetup
 ArithmeticFusedFutureFrameEntries.ArithmeticFusedFutureFrameEntries.
Import ArithmeticFusedFutureApplicationInputs.ArithmeticFusedFutureApplicationInputs (child, Domain, Range, Function, Argument, Classifier).
Local Abbreviation rn:=rename_term.
Local Abbreviation carrier:=ArithmeticTypingRowDescent.carrier. Local Abbreviation pool:=ArithmeticTypingRowDescent.pool_limit.
Local Abbreviation rows:=ArithmeticFusedIndexedMemoryFamily.rows. Local Abbreviation frame:=ArithmeticFusedFutureFamilyInstance.family.
Local Abbreviation retained O s:=(ArithmeticFusedMemorySource.Retained (ArithmeticFusedFramedFunding.seed s) O).
Local Abbreviation reserve:=ArithmeticFusedSourceRange.reserve. Local Abbreviation sort:=(unary TSort).
Local Abbreviation pi:=(binary TPi). Local Abbreviation ext:=(binary GExtend). Local Abbreviation app:=(binary TApp).
Definition map f (p:nat->term) i:=rn f (p i).
Definition ar (p:nat->term) (i:child):=match i with Range=>Succ (p 0)|_=>p 0 end.
Definition ctx (p:nat->term) (i:child):=match i with Range=>ext (p 1) (p 4)|_=>p 1 end.
Definition tm (p:nat->term) (i:child):=p (match i with Domain=>4|Range=>5|Function=>2|Argument=>3|Classifier=>6 end).
Definition ty (p:nat->term) (i:child):=match i with Domain=>sort (p 9)|Range|Classifier=>sort (p 11)|Function=>pi (p 4) (p 5)|Argument=>p 4 end.
Inductive recursive:=Child (i:child)|NormalType|ReadArgument|ReadType.
Definition op (r:recursive):=match r with Child _=>Typing|NormalType=>Normal|ReadArgument|ReadType=>ReadN end.
Definition args (p:nat->term) (r:recursive):=match r with
 | Child i=>[ar p i;ctx p i;tm p i;ty p i]
 | NormalType=>[p 0;p 6] | ReadArgument=>[p 0;p 3;p 7;p 8] | ReadType=>[p 0;p 14;p 13;p 6] end.
Inductive external:=DomainGrade|CodomainGrade|Substitution.
Definition condition K (p:nat->term) (i:external):=match i with
 | DomainGrade=>fact (syntax_table K) (Succ (syntax_bound K)) Natural [p 9;p 10]
 | CodomainGrade=>fact (syntax_table K) (Succ (syntax_bound K)) Natural [p 11;p 12]
 | Substitution=>fact (syntax_table K) (Succ (syntax_bound K)) Substitute [Zero;p 8;p 5;p 14] end.
Lemma args_ren p r f:List.map (rn f) (args p r)=args (map f p) r.
Proof. destruct r as [i| | |];try reflexivity;destruct i;cbn [args ar ctx tm ty List.map map];repeat first [rewrite ArithmeticBinaryConstructors.binary_rename|rewrite ArithmeticArgumentPruning.unary_rename];reflexivity. Qed.
Lemma condition_ren K p i f:rename_formula f (condition K p i)=condition (rename_parameters f K) (map f p) i.
Proof. destruct i;unfold condition;rewrite fact_rename;reflexivity. Qed.

Record stage G O s k n w cash Z M j T L e g:=Stage {
 configured:ArithmeticFusedFutureFamilySetup.configured G s k n w cash Z;
 earlier:derives G (rows false (frame s k n w cash Z) (retained O s) M cash j);
 state:derives G (ArithmeticTypingRowDescent.state (origin s) j T L);
 previous_bound:derives G (Le T (pool (origin s)));
 last_bound:derives G (Le L (pool (origin s)));
 space:derives G (Le (reserve e M (Succ j)) cash);
 grade:derives G (Le (Add g (Succ j)) (carrier (origin s))) }.
Arguments configured {G O s k n w cash Z M j T L e g} _.
Arguments earlier {G O s k n w cash Z M j T L e g} _.
Arguments state {G O s k n w cash Z M j T L e g} _.
Arguments previous_bound {G O s k n w cash Z M j T L e g} _.
Arguments last_bound {G O s k n w cash Z M j T L e g} _.
Arguments space {G O s k n w cash Z M j T L e g} _.
Arguments grade {G O s k n w cash Z M j T L e g} _.
Definition move_stage G J f O s k n w cash Z M j T L e g (mv:ArithmeticFusedZeroFrameWitnesses.move G J f)
 (b:stage G O s k n w cash Z M j T L e g):stage J (rename_parameters f O) (move_setup f s)
 (rn f k) (rn f n) (rn f w) (rn f cash) (rn f Z) (rn f M) (rn f j) (rn f T) (rn f L) (rn f e) (rn f g).
Proof.
 constructor;[exact (ArithmeticFusedFutureFamilySetup.transport _ _ _ _ _ _ _ _ _ mv (configured b))| | |
 exact (mv _ (previous_bound b))|exact (mv _ (last_bound b))|exact (mv _ (space b))|exact (mv _ (grade b))].
 - pose proof (mv _ (earlier b)) as h;unfold rows in h;rewrite ArithmeticFusedStagedDispatch.Source.rows_ren,ArithmeticFusedFutureFamilyInstance.family_ren in h.
   match type of h with derives ?G0 _=>change (derives G0 (rows false (frame (move_setup f s) (rn f k) (rn f n) (rn f w) (rn f cash) (rn f Z))
   (ArithmeticFusedMemorySource.Retained (rn f (ArithmeticFusedFramedFunding.seed s)) (rename_parameters f O)) (rn f M) (rn f cash) (rn f j))) in h end.
   rewrite ArithmeticFusedOuterGrade.seed_ren in h;exact h.
 - pose proof (mv _ (state b)) as h;rewrite ArithmeticTypingRowDescent.state_ren in h;exact h.
Defined.
Record premises G K L p:=Premises {
 parent:derives G (ArithmeticTypedEnvironmentSyntax.typing K (p 0) (p 1) (app (p 2) (p 3)) (p 6));
 recrow:forall r,derives G (fact L (carrier K) (slot (op r)) (args p r));
 outside:forall i,derives G (condition K p i) }.
Arguments parent {G K L p} _. Arguments recrow {G K L p} _ _. Arguments outside {G K L p} _ _.
Definition move_premises G J f K L p (mv:ArithmeticFusedZeroFrameWitnesses.move G J f) (a:premises G K L p):
 premises J (rename_parameters f K) (rn f L) (map f p).
Proof.
 constructor.
 - pose proof (mv _ (parent a)) as h;rewrite ArithmeticTypedEnvironmentSyntax.typing_rename,ArithmeticBinaryConstructors.binary_rename in h;exact h.
 - intro r;pose proof (mv _ (recrow a r)) as h;rewrite fact_rename,args_ren in h;exact h.
 - intro i;rewrite <-condition_ren;exact (mv _ (outside a i)).
Defined.
Local Abbreviation v0:=ArithmeticFusedFutureBinderFamily.source_parameters.
Definition family O s k n w horizon Z g:=ArithmeticFusedOuterBinderInputs.family O s (v0 k n horizon Zero Zero) w Z g.
Definition child_spec O s k n w horizon Z g (p:nat->term) (i:child):=
 ArithmeticFusedIndexedMemoryFamily.spec (family O s k n w horizon Z g) (ar p i) (ctx p i) (tm p i) (ty p i).
Section Earlier.
Context (G:list formula) (O:parameters) (s:setup) (k n w cash Z M j T L e g:term) (p:nat->term)
 (b:stage G O s k n w cash Z M j T L e g) (a:premises G (origin s) L p).
Definition original r:derives G (ArithmeticNormalizedFacts.fact (normal_table (origin s)) (carrier (origin s)) (op r) (args p r)).
Proof. eapply ArithmeticFusedIndexedProductClause.original;[exact (and_left _ _ _ (ArithmeticFusedFutureFamilySetup.evidence (configured b)))|exact (state b)|exact (recrow a r)]. Defined.
Definition child_at i horizon level (reach:derives G (Le (reserve horizon M j) cash)) (index:derives G (Le (Add level j) (carrier (origin s)))):
 derives G (child_spec O s k n w horizon Z level p i).
Proof.
 exact (ArithmeticFusedIndexedMemoryFamily.child G (frame s k n w cash Z) (retained O s) M cash j T L horizon level _ _ _ _
  (earlier b) (state b) (previous_bound b) (last_bound b) (recrow a (Child i)) reach index).
Defined.
Definition strict i horizon extra (span:derives G (Le horizon (Add extra e))) (fit:derives G (Le extra (Succ M))):
 derives G (child_spec O s k n w horizon Z (Succ g) p i).
Proof.
 eapply child_at;[|exact (ArithmeticFusedPathBudget.descend _ _ _ _ (grade b))].
 eapply transitive;[apply ArithmeticAdditionOrder.left_monotone;exact span|].
 eapply transitive;[apply ArithmeticFusedSourceRange.debit;exact fit|exact (space b)].
Defined.
End Earlier.
End ArithmeticFusedOuterApplicationChildren.
Print Assumptions ArithmeticFusedOuterApplicationChildren.original.
Print Assumptions ArithmeticFusedOuterApplicationChildren.strict.
