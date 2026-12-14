(** A variable of a specified sort may be read in a checker independent of
    the source typing. The numeral in that read identifies the original
    declaration through functionality. The existing sorted declaration map
    then gives the precise original grade. *)
From Stdlib Require Import Lists.List Lia.
From PTSrk.SelfConsistency Require Import StructuralCodes ElementaryArithmeticSyntax ElementaryArithmetic ArithmeticEquality ArithmeticLogicalDeductions ArithmeticOrderDeductions
 ArithmeticCheckerProgram ArithmeticCheckerFacts ArithmeticNormalizedProgram ArithmeticNormalizedFacts ArithmeticHereditaryNormalSetup ArithmeticTypedEnvironmentSyntax
 ArithmeticFusedPathDeclarationVariableChild ArithmeticFusedPathDeclarationHead ArithmeticFusedPathDeclarationSortRanks ArithmeticFusedPathDeclarationSquarePrice
 ArithmeticFusedSymbolicVariableSource ArithmeticFusedSymbolicVariableTarget ArithmeticFusedSymbolicMappedVariable ArithmeticFusedSymbolicOffsetRoot ArithmeticFusedSymbolicOffsetSite
 ArithmeticFusedSymbolicOffsetEvidence ArithmeticFusedSymbolicOffsetLambdaPath ArithmeticFusedSymbolicVariableDepth ArithmeticProjectedBinderWeakening ArithmeticSortedLookupMap
 ArithmeticVariableIndexObservation ArithmeticSelectedVariableClassifier ArithmeticNaturalFunctionality ArithmeticCapturedBinderRows ArithmeticTypedSourceLeafPackets ArithmeticTypedSourcePackets
 ArithmeticTypedSourceTransfer ArithmeticFusedSymbolicFreshLookup ArithmeticSourceSubstitutionReadbackPrice ArithmeticAuxiliaryTypingConstructors
 ArithmeticTermTowerBounds ArithmeticFactTransport ArithmeticArgumentPruning ArithmeticParallelPassObservation ArithmeticTypingOffsetParameters ArithmeticFusedPathDeclarationNeutralVariables.
Module ArithmeticFusedPathDeclarationVariableRank.
Import ListNotations StructuralCodes ElementaryArithmeticSyntax.ElementaryArithmeticSyntax ElementaryArithmetic.ElementaryArithmetic ArithmeticEquality.ArithmeticEquality
 ArithmeticLogicalDeductions.ArithmeticLogicalDeductions ArithmeticOrderDeductions.ArithmeticOrderDeductions ArithmeticCheckerProgram.ArithmeticCheckerProgram
 ArithmeticCheckerFacts.ArithmeticCheckerFacts ArithmeticHereditaryNormalSetup.ArithmeticHereditaryNormalSetup ArithmeticTermTowerBounds.ArithmeticTermTowerBounds.
Module H:=ArithmeticFusedPathDeclarationHead.ArithmeticFusedPathDeclarationHead.
Module S:=ArithmeticFusedPathDeclarationSortRanks.ArithmeticFusedPathDeclarationSortRanks.
Module M:=ArithmeticFusedSymbolicMappedVariable.ArithmeticFusedSymbolicMappedVariable.
Module O:=ArithmeticTypingOffsetParameters.ArithmeticTypingOffsetParameters.
Local Abbreviation rn:=rename_term. Local Abbreviation ren:=ArithmeticParallelPassObservation.ren. Local Abbreviation dst:=ArithmeticFusedSymbolicOffsetRoot.target.
Local Abbreviation ty:=ArithmeticTypedEnvironmentSyntax.typing. Local Abbreviation wf:=ArithmeticTypedSourceLeafPackets.wf. Local Abbreviation row:=ArithmeticCapturedBinderRows.row.
Local Abbreviation inc:=ArithmeticTypedSourceTransfer.includes. Local Abbreviation num:=ArithmeticTypedSourcePackets.nat_value.
Local Abbreviation bp:=ArithmeticFusedPathDeclarationSquarePrice.bounds. Local Abbreviation radius:=ArithmeticFusedPathDeclarationSquarePrice.radius.
Local Abbreviation get Q D i X:=(fact(syntax_table Q)(Succ(syntax_bound Q))Lookup[D;i;X]). Local Abbreviation var:=(unary TVar). Local Abbreviation srt:=(unary TSort).
Local Abbreviation map0 Q Z:=(ArithmeticSortedLookupMap.mapped(syntax_bound Q)(syntax_table Q)(syntax_bound Z)(syntax_table Z)).
Local Abbreviation typed:=ArithmeticProjectedBinderWeakening.typed. Local Abbreviation index:=ArithmeticFusedSymbolicVariableSource.index.
Local Ltac field h:=first [exact h|exact(and_left _ _ _ h)|let a:=constr:(and_right _ _ _ h)in field a].
Local Ltac eqs:=repeat first[split|exact tt|apply eq_reflexivity|assumption].
Local Ltac take m h law:=let a:=fresh in pose proof(m _ h)as a;rewrite law in a;exact a.
Local Opaque iterate.
Definition lookup G Q Z n C a X i (mq:derives G(conditions Q))(mz:derives G(conditions Z))(incl:derives G(inc Q Z))
 (old:derives G(ty Q n C(var a)X))(target:derives G(num Z a i)):derives G(get Q C i X).
Proof.
 eapply(ArithmeticVariableIndexObservation.observe G Q n C a X _ mq old);intros J f j m src;rewrite fact_rename.
 pose(P:=rename_parameters f Q). pose(W:=rename_parameters f Z).
 pose proof(m _ old)as o0;rewrite ArithmeticTypedEnvironmentSyntax.typing_rename,ArithmeticArgumentPruning.unary_rename in o0.
 pose(lk:=and_right _ _ _ (ArithmeticSelectedVariableClassifier.at_index J P(rn f n)(rn f C)(rn f a)j(rn f X)ltac:(take m mq conditions_rename)src o0)).
 pose(i0:=ArithmeticTypedSourceTransfer.numeric J P W Natural [rn f a;j]ltac:(take m incl ArithmeticTypedSourceTransfer.includes_rename)src).
 pose proof(m _ target)as nn;unfold num in nn;rewrite fact_rename in nn.
 pose(eq:=ArithmeticNaturalFunctionality.natural_unique J(syntax_bound W)(syntax_table W)(rn f a)j(rn f i)(original_model _ _ ltac:(take m mz conditions_rename))i0 nn).
 eapply ArithmeticFactTransport.transport;[|exact lk];eqs.
Qed.
Definition sorted G Q Z n C k u a c x h z D V (mq:derives G(conditions Q))(mz:derives G(conditions Z))(incl:derives G(inc Q Z))
 (mapped:derives G(map0 Q Z C D k V))(operand:derives G(typed Z n D u V))(old:derives G(ty Q(Succ n)C(var a)(srt c))):
 ArithmeticFusedSymbolicVariableTarget.obligations G Z Z n C k u a(srt c)x h z D(srt c).
Proof.
 intros J f mode i b m data;rewrite ArithmeticArgumentPruning.unary_rename in *.
 pose(P:=rename_parameters f Q). pose(W:=rename_parameters f Z).
 pose proof(m _ old)as t;rewrite ArithmeticTypedEnvironmentSyntax.typing_rename,!ArithmeticArgumentPruning.unary_rename in t.
 pose(num0:=and_left _ _ _ data).
 eapply(M.use J mode P W(rn f n)(rn f C)(rn f k)(rn f u)(rn f c)(rn f D)(rn f V)i);
 [take m mq conditions_rename|take m mapped ArithmeticSortedLookupMap.mapped_ren|take m operand ArithmeticProjectedBinderWeakening.typed_ren|
 eapply(lookup J P W(Succ(rn f n))(rn f C)(rn f a)(srt(rn f c))(index mode i(rn f k)));
 [take m mq conditions_rename|take m mz conditions_rename|take m incl ArithmeticTypedSourceTransfer.includes_rename|exact t|exact num0]|
 destruct mode;[field data|apply eq_reflexivity|field data]].
Qed.
Definition outside G Q Z P v n C k u D V t a c x h z
 (mq:derives G(conditions Q))(mz:derives G(conditions Z))(mp:derives G(conditions P))(incl:derives G(inc Q Z))(qv:derives G(bp Q v))(pv:derives G(bp P(iterate 1150 v)))(room:derives G(radius v Z))
 (bn:derives G(Le n(iterate 1200 v)))(bd:derives G(Le D(iterate 1200 v)))(cut:derives G(Le k n))(formed:derives G(wf Z n D))
 (mapped:derives G(map0 Q Z C D k V))(operand:derives G(typed Z n D u V))(old:derives G(ty Q(Succ n)C t(srt c)))(shape:derives G(Eq t(var a)))(seen:derives G(row P n k u t x h z)):
 derives G(ty Z n D z(srt c)).
Proof.
 assert(lit:derives G(ty Q(Succ n)C(var a)(srt c)))by(eapply ArithmeticFactTransport.transport;[|exact old];eqs).
 pose(upper:=increasing 1200 G v). assert(fit:derives G(Le(iterate 1150 v)(iterate 3413 v)))by(apply height_monotone;lia).
 assert(pz:derives G(inc P Z))by(apply and_intro;[apply ArithmeticTypedSourceTransfer.joint;exact mp|apply and_intro;[apply ArithmeticTypedSourceTransfer.joint;exact mz|apply and_intro;
 eapply transitive;[exact(and_left _ _ _ pv)|eapply transitive;[exact fit|exact(and_left _ _ _ room)]|exact(and_right _ _ _ pv)|eapply transitive;[exact fit|exact(and_right _ _ _ room)]]]]).
 pose(last:=ArithmeticFusedSymbolicFreshLookup.row_up _ _ _ _ _ _ _ _ _ _ pz seen).
 pose(origin:=ArithmeticTypedSourceTransfer.auxiliary G Q Z ArithmeticNormalizedProgram.Typing[Succ n;C;t;srt c]incl old). pose(joint:=ArithmeticTypedSourceTransfer.joint _ _ mz).
 assert(self:derives G(inc Z Z))by(apply and_intro;[exact joint|apply and_intro;[exact joint|apply and_intro;apply reflexive]]).
 eapply(ArithmeticFusedPathDeclarationVariableChild.physical_at G Z Z(iterate 1200 v) n C k u t a(srt c)x h z D(srt c)mz mz self(ArithmeticFusedPathDeclarationVariableChild.room G Z v(iterate 1200 v)room(reflexive _ _))bn bd);
 [eapply transitive;[exact(ArithmeticAuxiliaryTypingConstructors.auxiliary_field _ _ _ ArithmeticNormalizedProgram.Typing[Succ n;C;t;srt c]3 old)|eapply transitive;[exact(and_right _ _ _ qv)|exact upper]]|
 eapply transitive;[exact(transitive _ _ _ _ (ArithmeticSourceSubstitutionReadbackPrice.read_field _ _ _ _ _ _ 3 (and_right _ _ _ seen))(and_right _ _ _ pv))|apply height_monotone;lia]|
 exact cut|exact formed|exact origin|exact last|exact shape|exact(sorted _ _ _ _ _ _ _ _ _ _ _ _ _ _ mq mz incl mapped operand lit)].
Qed.
Theorem on_path G Q F T A budget v r p q root s D C P t a c x h z
 (b:H.basis G Q F T A budget v r p q root s D C)(mp:derives G(conditions P))(small:derives G(bp P(iterate 1150 v)))
 (orig:derives G(ty Q(Succ(s 0))(s 1)t(srt c)))(shape:derives G(Eq t(var a)))(seen:derives G(row P(s 0)(s 2)(s 3)t x h z)):derives G(ty(dst F T A)(s 0)D z(srt c)).
Proof.
 pose(hit:=and_left _ _ _ (and_right _ _ _ (H.physical b))).
 pose(st:=ArithmeticFusedSymbolicOffsetLambdaPath.travel _ _ _ _ _ _ _ _ _ _ _ _ _ (H.ready b)(H.frame b)(H.start b)hit).
 pose(w:=S.wf_here _ _ _ _ _ _ _ _ _ _ _ _ _ _ b). pose(box:=S.dimensions _ _ _ _ _ _ _ _ _ _ _ _ _ _ b).
 pose(chosen:=imp_elim _ _ _ (and_right _ _ _ (and_right _ _ _ st))w).
 eapply ArithmeticFusedSymbolicOffsetEvidence.open0;[exact chosen|].
 intros J g V m pt;rewrite ArithmeticTypedEnvironmentSyntax.typing_rename,ArithmeticArgumentPruning.unary_rename.
 pose(step:=H.later _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ m b).
 pose proof(m _ st)as reached;rewrite ArithmeticFusedSymbolicOffsetSite.site_ren in reached. pose proof(m _ box)as bounds;cbn [rename_formula]in bounds;rewrite iterate_rename in bounds.
 pose proof(m _ small)as boundsP;rewrite ArithmeticFusedPathDeclarationSquarePrice.bounds_ren,iterate_rename in boundsP.
 eapply(outside J(rename_parameters g Q)(dst(O.rename_parameters g F)(rn g T)(rn g A))(rename_parameters g P)(rn g v)(rn g(s 0))(rn g(s 1))(rn g(s 2))(rn g(s 3))(rn g D)V(rn g t)(rn g a)(rn g c)(rn g x)(rn g h)(rn g z));
 [field(H.ready step)|exact(and_left _ _ _ (and_right _ _ _ (H.ready step)))|take m mp conditions_rename|exact(H.inside step)|exact(H.small step)|exact boundsP|exact(H.funds step)|
 eapply transitive;[field bounds|apply height_monotone;lia]|eapply transitive;[field bounds|apply height_monotone;lia]|exact(ArithmeticFusedSymbolicVariableDepth.below _ _ _ _ (and_left _ _ _ reached))|exact(S.wf_here _ _ _ _ _ _ _ _ _ _ _ _ _ _ step)|field(and_right _ _ _ pt)|field(and_right _ _ _ pt)|
 pose proof(m _ orig)as tt;rewrite ArithmeticTypedEnvironmentSyntax.typing_rename,ArithmeticArgumentPruning.unary_rename in tt;exact tt|
 pose proof(m _ shape)as sh;cbn [rename_formula]in sh;rewrite ArithmeticArgumentPruning.unary_rename in sh;exact sh|take m seen ArithmeticCapturedBinderRows.row_ren].
Qed.
End ArithmeticFusedPathDeclarationVariableRank.
Print Assumptions ArithmeticFusedPathDeclarationVariableRank.on_path.
