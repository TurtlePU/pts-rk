(** Fixed resources of the original table induction. The binder provider
    and all budgets are chosen before a source row or an insertion is read. *)
From Stdlib Require Import Lists.List.
From PTSrk.SelfConsistency Require Import ElementaryArithmeticSyntax ElementaryArithmetic ArithmeticLogicalDeductions
 ArithmeticClauseFormula ArithmeticCallSyntax ArithmeticCheckerProgram ArithmeticHereditaryNormalSetup
 ArithmeticFixedOriginInterpretation ArithmeticTypingOffsetParameters ArithmeticFusedZeroFrameBounds ArithmeticFusedZeroFrameProvider
 ArithmeticFusedFutureAnchor ArithmeticFusedBinderAllowance ArithmeticPolynomialWorkerScope ArithmeticFusedZeroFrameWitnesses ArithmeticFusedGradedLookup ArithmeticFusedFutureGuardedWorld ArithmeticSupportedLiftActions
 ArithmeticWorkerBodyRankOneResult ArithmeticScopePolynomialRecovery ArithmeticRawNormalRecoverySyntax ArithmeticFusedDomainQuotation
 ArithmeticFusedFramedRows.
Module ArithmeticFusedFramedSetup.
Import ListNotations ElementaryArithmeticSyntax.ElementaryArithmeticSyntax ElementaryArithmetic.ElementaryArithmetic
 ArithmeticLogicalDeductions.ArithmeticLogicalDeductions ArithmeticCheckerProgram.ArithmeticCheckerProgram
 ArithmeticFusedFramedRows.ArithmeticFusedFramedRows.
Local Abbreviation rn:=rename_term. Local Abbreviation fixed:=ArithmeticFixedOriginInterpretation.seed.
Local Abbreviation code:=ArithmeticWorkerBodyRankOneResult.code.
Local Abbreviation D0:=ArithmeticFusedZeroFrameBounds.data.
Record ready (G:list formula) (F0:F.family) (p:R.parameters):=Ready {
 width:term; size:term;
 provider:ArithmeticFusedZeroFrameProvider.provider G F0;
 data_bound:derives G (Le (D0 F0) (F.box F0));
 dst_size:B.K.syntax_bound (F.destination F0)=R.Q.out_bound (R.core p);
 dst_table:B.K.syntax_table (F.destination F0)=R.Q.out_original (R.core p);
 fixed_origin:fixed (F.target_prefix F0)=fixed (R.core p);
 root_ok:derives G (Le (R.root p) (F.target_scope F0));
 normal_room:derives G (And (Le (B.K.syntax_bound (F.terminal F0)) (R.Q.src_bound (R.core p)))
                            (Le (B.K.normal_bound (F.terminal F0)) (R.Q.src_bound (R.core p))));
 grade_room:derives G (B.L.room (R.core p) (R.seed p) (B.top (F.origin F0) p));
 world_room:derives G (R.W.room (R.world p Zero));
 span:derives G (Le (Add (Succ (B.K.normal_bound (F.terminal F0))) (R.Q.amount (R.core p))) width);
 width_price:derives G (Le width (R.price p));
 code_price:derives G (Le (code width) (R.price p));
 code_seed:derives G (Le (code width) (R.seed p));
 head:derives G (Le (invoke Scope [width;code width]) size);
 scope_room:derives G (Le (ArithmeticScopePolynomialRecovery.capacity size) (R.Q.src_bound (R.core p)));
 raw_room:derives G (Le (ArithmeticRawNormalRecoverySyntax.limit size) (R.Q.src_bound (R.core p)));
 quote_room:derives G (Le (Add (ArithmeticPolynomialWorkerScope.capacity (R.price p)) (ArithmeticFusedDomainQuotation.capacity (R.price p))) (R.Q.src_bound (R.core p))) }.
Arguments width {G F0 p} _.
Arguments size {G F0 p} _.
Arguments provider {G F0 p} _.
Arguments data_bound {G F0 p} _.
Arguments dst_size {G F0 p} _.
Arguments dst_table {G F0 p} _.
Arguments fixed_origin {G F0 p} _.
Arguments root_ok {G F0 p} _.
Arguments normal_room {G F0 p} _.
Arguments grade_room {G F0 p} _.
Arguments world_room {G F0 p} _.
Arguments span {G F0 p} _.
Arguments width_price {G F0 p} _.
Arguments code_price {G F0 p} _.
Arguments code_seed {G F0 p} _.
Arguments head {G F0 p} _.
Arguments scope_room {G F0 p} _.
Arguments raw_room {G F0 p} _.
Arguments quote_room {G F0 p} _.
Definition carry G H f F0 p (mv:ArithmeticFusedZeroFrameWitnesses.move G H f) (r:ready G F0 p):
 ready H (F.rename_family f F0) (R.map (rn f) p).
Proof.
 refine (Ready _ _ _ (rn f (width r)) (rn f (size r)) (ArithmeticFusedZeroFrameProvider.next _ _ _ mv _ (provider r)) _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _).
 - pose proof (mv _ (data_bound r)) as h;cbn [rename_formula] in h;unfold D0 in h;rewrite ArithmeticSupportedLiftActions.data_limit_rename in h;exact h.
 - change (rn f (B.K.syntax_bound (F.destination F0))=rn f (R.Q.out_bound (R.core p)));rewrite (dst_size r);reflexivity.
 - change (rn f (B.K.syntax_table (F.destination F0))=rn f (R.Q.out_original (R.core p)));rewrite (dst_table r);reflexivity.
 - change (fixed (R.Q.rename_parameters f (F.target_prefix F0))=fixed (R.Q.rename_parameters f (R.core p))).
   rewrite <-!ArithmeticFixedOriginInterpretation.seed_rename,(fixed_origin r);reflexivity.
 - exact (mv _ (root_ok r)).
 - exact (mv _ (normal_room r)).
 - pose proof (mv _ (grade_room r)) as h;unfold B.L.room in h;cbn [rename_formula] in h;rewrite ArithmeticFusedFutureAnchor.floor_ren,ArithmeticFusedBinderAllowance.cap_ren in h;exact h.
 - pose proof (mv _ (world_room r)) as h;rewrite R.W.room_ren in h;exact h.
 - exact (mv _ (span r)).
 - exact (mv _ (width_price r)).
 - pose proof (mv _ (code_price r)) as h;cbn [rename_formula] in h;rewrite ArithmeticWorkerBodyRankOneResult.code_rename in h;exact h.
 - pose proof (mv _ (code_seed r)) as h;cbn [rename_formula] in h;rewrite ArithmeticWorkerBodyRankOneResult.code_rename in h;exact h.
 - pose proof (mv _ (head r)) as h;cbn [rename_formula] in h;rewrite ArithmeticCallSyntax.invoke_rename in h;cbn [map] in h;
   rewrite ArithmeticWorkerBodyRankOneResult.code_rename in h;exact h.
 - pose proof (mv _ (scope_room r)) as h;cbn [rename_formula] in h;rewrite ArithmeticScopePolynomialRecovery.capacity_rename in h;exact h.
 - pose proof (mv _ (raw_room r)) as h;cbn [rename_formula] in h;rewrite ArithmeticRawNormalRecoverySyntax.limit_rename in h;exact h.
 - pose proof (mv _ (quote_room r)) as h;cbn [rename_formula] in h;cbn [rename_term] in h;rewrite ArithmeticPolynomialWorkerScope.capacity_rename,ArithmeticFusedDomainQuotation.capacity_rename in h;exact h.
Defined.
End ArithmeticFusedFramedSetup.
Print Assumptions ArithmeticFusedFramedSetup.carry.
