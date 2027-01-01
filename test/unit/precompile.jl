using MatchMaker
using Test

@test !isdefined(MatchMaker, :ordered_pattern)
@test !isdefined(MatchMaker, :rewrite_subject)
